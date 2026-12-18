-- Prove2me | solution 1 for DepthOneCSS.tess_ccz
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:03:03.919638+00:00
-- url     : https://prove2.me/submissions/72ef478c-2e0c-410f-8e97-99ba45a76c7b

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_50.hex_f7.Def_DepthOneCSS_Tesseract

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace TessAux

/-- `±1` according to a parity bit. -/
def sgnZ (p : ZMod 2) : ℤ := if p = 0 then 1 else -1

/-- `-1` for `T` (even `x₁ + x₂ + x₃`), `+1` for `T†`. -/
def sig (x : TVert) : ℤ := if x 0 + x 1 + x 2 = 0 then -1 else 1

/-- The joining pairs `{x, x + e₄}` with `x₄ = 0`. -/
def S0 : Finset TVert := univ.filter fun x : TVert => x 3 = 0

/-- The integer phase exponent of the layer (in units of `π/8`). -/
def Kf (y : BVec TVert) : ℤ := ∑ x ∈ S0, sig x * sgnZ (y x + y (x + e4))

lemma x_ne_xe4 (x : TVert) : x ≠ x + e4 := by
  intro h
  have := congrFun h 3
  simp [e4] at this

lemma parity_joining (x : TVert) (y : BVec TVert) :
    parity (joiningPair x) y = y x + y (x + e4) := by
  unfold parity joiningPair
  rw [Finset.sum_pair (x_ne_xe4 x)]

lemma factor_diag (x : TVert) :
    (if x 0 + x 1 + x 2 = 0 then tParity (joiningPair x) else tParityDag (joiningPair x)) =
      Matrix.diagonal (fun y => Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * I *
        ((sig x * sgnZ (y x + y (x + e4)) : ℤ) : ℂ))) := by
  unfold tParityDag tParity
  split_ifs with h
  · congr 1
    funext y
    rw [parity_joining]
    congr 1
    simp only [sig, h, if_true, sgnZ]
    split_ifs <;> push_cast <;> ring
  · rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext y
    simp only [Pi.star_apply, parity_joining]
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [sig, h, if_false, sgnZ]
    split_ifs <;> simp [Complex.conj_ofReal, map_ofNat]

lemma list_prod_diagonal {α : Type*} (l : List α) (f : α → BVec TVert → ℂ) :
    (l.map (fun a => Matrix.diagonal (f a))).prod =
      Matrix.diagonal (fun y => (l.map (fun a => f a y)).prod) := by
  induction l with
  | nil => simp [Matrix.diagonal_one]
  | cons a l ih => simp [ih, Matrix.diagonal_mul_diagonal]

lemma layer_diag : tessTLayer =
    Matrix.diagonal (fun y => Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * I * ((Kf y : ℤ) : ℂ))) := by
  unfold tessTLayer
  simp only [factor_diag]
  rw [list_prod_diagonal]
  congr 1
  funext y
  rw [Finset.prod_map_toList, ← Complex.exp_sum]
  congr 1
  rw [← Finset.mul_sum]
  unfold Kf S0
  push_cast
  rfl

/-- The eight vertices with `x₄ = 0`, in the order `000, 100, 010, 110, 001, 101, 011, 111`. -/
def vk : Fin 8 → TVert :=
  ![tv 0 0 0 0, tv 1 0 0 0, tv 0 1 0 0, tv 1 1 0 0, tv 0 0 1 0, tv 1 0 1 0, tv 0 1 1 0, tv 1 1 1 0]

/-- The eight pair parities `y_x + y_{x+e₄}`. -/
def pvec (y : BVec TVert) : Fin 8 → ZMod 2 := fun k => y (vk k) + y (vk k + e4)

/-- The phase exponent as a function of the pair parities. -/
def Kp (p : Fin 8 → ZMod 2) : ℤ :=
  -sgnZ (p 0) + sgnZ (p 1) + sgnZ (p 2) - sgnZ (p 3) + sgnZ (p 4) - sgnZ (p 5) - sgnZ (p 6) +
    sgnZ (p 7)

lemma S0_eq : S0 = {vk 0, vk 1, vk 2, vk 3, vk 4, vk 5, vk 6, vk 7} := by
  unfold S0 vk tv
  decide

lemma Kf_eq (y : BVec TVert) : Kf y = Kp (pvec y) := by
  unfold Kf
  rw [S0_eq]
  rw [Finset.sum_insert (by unfold vk tv; decide), Finset.sum_insert (by unfold vk tv; decide),
    Finset.sum_insert (by unfold vk tv; decide), Finset.sum_insert (by unfold vk tv; decide),
    Finset.sum_insert (by unfold vk tv; decide), Finset.sum_insert (by unfold vk tv; decide),
    Finset.sum_insert (by unfold vk tv; decide), Finset.sum_singleton]
  have s0 : sig (vk 0) = -1 := by unfold sig vk tv; decide
  have s1 : sig (vk 1) = 1 := by unfold sig vk tv; decide
  have s2 : sig (vk 2) = 1 := by unfold sig vk tv; decide
  have s3 : sig (vk 3) = -1 := by unfold sig vk tv; decide
  have s4 : sig (vk 4) = 1 := by unfold sig vk tv; decide
  have s5 : sig (vk 5) = -1 := by unfold sig vk tv; decide
  have s6 : sig (vk 6) = -1 := by unfold sig vk tv; decide
  have s7 : sig (vk 7) = 1 := by unfold sig vk tv; decide
  rw [s0, s1, s2, s3, s4, s5, s6, s7]
  unfold Kp pvec
  ring

lemma pvec_add (y y' : BVec TVert) : pvec (y + y') = pvec y + pvec y' := by
  funext k; simp only [pvec, Pi.add_apply]; ring

lemma pvec_smul (c : ZMod 2) (y : BVec TVert) : pvec (c • y) = c • pvec y := by
  funext k; simp only [pvec, Pi.smul_apply, smul_eq_mul]; ring

lemma pvec_zero : pvec 0 = 0 := by
  funext k; simp [pvec]

lemma pvec_sum {α : Type*} (s : Finset α) (f : α → BVec TVert) :
    pvec (∑ a ∈ s, f a) = ∑ a ∈ s, pvec (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pvec_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pvec_add, ih]

/-- The tesseract checks. -/
def tchecks : List (BVec TVert) :=
  (List.finRange 4).map (fun i => ind (univ.filter fun x : TVert => x i = 1)) ++
    [ind (univ.filter fun x : TVert => ∑ i, x i = 0)]

lemma tess_SX : tesseract.SX = Submodule.span (ZMod 2) {v | v ∈ tchecks} := rfl
lemma tess_SZ : tesseract.SZ = Submodule.span (ZMod 2) {v | v ∈ tchecks} := rfl

/-- Stabilizers have constant pair parities. -/
lemma pvec_SX (g : BVec TVert) (hg : g ∈ tesseract.SX) : pvec g = fun _ => pvec g 0 := by
  rw [tess_SX] at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    simp only [tchecks, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton, Set.mem_ofPred_eq] at hx
    rcases hx with ⟨i, rfl⟩ | rfl
    · funext k
      revert i k
      unfold pvec vk tv ind e4
      decide
    · funext k
      revert k
      unfold pvec vk tv ind e4
      decide
  | zero => rw [pvec_zero]; rfl
  | add x y _ _ hx hy =>
    rw [pvec_add, hx, hy]
    funext k
    simp
  | smul a x _ hx =>
    rw [pvec_smul, hx]
    funext k
    simp

/-- `Kp` in eight explicit arguments. -/
def Kp8 (p0 p1 p2 p3 p4 p5 p6 p7 : ZMod 2) : ℤ :=
  -sgnZ p0 + sgnZ p1 + sgnZ p2 - sgnZ p3 + sgnZ p4 - sgnZ p5 - sgnZ p6 + sgnZ p7

lemma Kp_eq8 (p : Fin 8 → ZMod 2) : Kp p = Kp8 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) :=
  rfl

lemma Kp8_shift : ∀ p0 p1 p2 p3 p4 p5 p6 p7 c : ZMod 2,
    p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 = 0 → p1 + p3 + p5 + p7 = 0 →
    p2 + p3 + p6 + p7 = 0 → p4 + p5 + p6 + p7 = 0 →
    Kp8 (p0 + c) (p1 + c) (p2 + c) (p3 + c) (p4 + c) (p5 + c) (p6 + c) (p7 + c) % 16 =
      Kp8 p0 p1 p2 p3 p4 p5 p6 p7 % 16 := by
  unfold Kp8 sgnZ
  decide

lemma Kp8_ccz : ∀ l1 l2 l3 c : ZMod 2,
    Kp8 (l1 + l2 + l3 + c) (l2 + l3 + c) (l1 + l3 + c) (l3 + c) (l1 + l2 + c) (l2 + c)
      (l1 + c) c % 16 = 8 * ((l1 * l2 * l3).val : ℤ) % 16 := by
  unfold Kp8 sgnZ
  decide

lemma dot_ind (y : BVec TVert) (S : Finset TVert) : ind S ⬝ᵥ y = ∑ v ∈ S, y v := by
  simp only [dotProduct, ind, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma filt0 : (univ.filter fun x : TVert => x 0 = 1) =
    {vk 1, vk 1 + e4, vk 3, vk 3 + e4, vk 5, vk 5 + e4, vk 7, vk 7 + e4} := by
  unfold vk tv e4; decide

lemma filt1 : (univ.filter fun x : TVert => x 1 = 1) =
    {vk 2, vk 2 + e4, vk 3, vk 3 + e4, vk 6, vk 6 + e4, vk 7, vk 7 + e4} := by
  unfold vk tv e4; decide

lemma filt2 : (univ.filter fun x : TVert => x 2 = 1) =
    {vk 4, vk 4 + e4, vk 5, vk 5 + e4, vk 6, vk 6 + e4, vk 7, vk 7 + e4} := by
  unfold vk tv e4; decide

lemma univ_tv : (univ : Finset TVert) =
    {vk 0, vk 0 + e4, vk 1, vk 1 + e4, vk 2, vk 2 + e4, vk 3, vk 3 + e4,
      vk 4, vk 4 + e4, vk 5, vk 5 + e4, vk 6, vk 6 + e4, vk 7, vk 7 + e4} := by
  unfold vk tv e4; decide

lemma ones_eq : (fun _ => 1 : BVec TVert) = ∑ u ∈ tchecks.toFinset, u := by
  unfold tchecks
  funext x
  revert x
  decide

lemma perp_constraints (y : BVec TVert) (hy : y ∈ perp tesseract.SZ) :
    pvec y 0 + pvec y 1 + pvec y 2 + pvec y 3 + pvec y 4 + pvec y 5 + pvec y 6 + pvec y 7 = 0 ∧
    pvec y 1 + pvec y 3 + pvec y 5 + pvec y 7 = 0 ∧
    pvec y 2 + pvec y 3 + pvec y 6 + pvec y 7 = 0 ∧
    pvec y 4 + pvec y 5 + pvec y 6 + pvec y 7 = 0 := by
  have hgen : ∀ u ∈ tchecks, u ⬝ᵥ y = 0 := fun u hu =>
    hy u (by rw [tess_SZ]; exact Submodule.subset_span hu)
  have h0 := hgen _ (by simp [tchecks] : ind (univ.filter fun x : TVert => x 0 = 1) ∈ tchecks)
  have h1 := hgen _ (by simp [tchecks] : ind (univ.filter fun x : TVert => x 1 = 1) ∈ tchecks)
  have h2 := hgen _ (by simp [tchecks] : ind (univ.filter fun x : TVert => x 2 = 1) ∈ tchecks)
  have hall : (fun _ => 1 : BVec TVert) ⬝ᵥ y = 0 := by
    have := hy (fun _ => 1) (by
      rw [ones_eq, tess_SZ]
      exact Submodule.sum_mem _ fun u hu => Submodule.subset_span (List.mem_toFinset.mp hu))
    exact this
  rw [dot_ind, filt0] at h0
  rw [dot_ind, filt1] at h1
  rw [dot_ind, filt2] at h2
  simp only [dotProduct, one_mul] at hall
  rw [univ_tv] at hall
  repeat rw [Finset.sum_insert (by unfold vk tv e4; decide)] at h0
  repeat rw [Finset.sum_insert (by unfold vk tv e4; decide)] at h1
  repeat rw [Finset.sum_insert (by unfold vk tv e4; decide)] at h2
  repeat rw [Finset.sum_insert (by unfold vk tv e4; decide)] at hall
  rw [Finset.sum_singleton] at h0 h1 h2 hall
  unfold pvec
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hall
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2

def t01 : TPair := tpair 0 1 (by decide)
def t02 : TPair := tpair 0 2 (by decide)
def t03 : TPair := tpair 0 3 (by decide)
def t12 : TPair := tpair 1 2 (by decide)
def t13 : TPair := tpair 1 3 (by decide)
def t23 : TPair := tpair 2 3 (by decide)

lemma univ_tpair : (univ : Finset TPair) = {t01, t02, t03, t12, t13, t23} := by
  unfold t01 t02 t03 t12 t13 t23 tpair
  decide

lemma pv01 : pvec (tessXbar t01) = 0 := by
  funext k; revert k; unfold pvec vk tv tessXbar t01 tpair e4 ind; decide
lemma pv02 : pvec (tessXbar t02) = 0 := by
  funext k; revert k; unfold pvec vk tv tessXbar t02 tpair e4 ind; decide
lemma pv12 : pvec (tessXbar t12) = 0 := by
  funext k; revert k; unfold pvec vk tv tessXbar t12 tpair e4 ind; decide
lemma pv03 : pvec (tessXbar t03) = ![1, 0, 1, 0, 1, 0, 1, 0] := by
  funext k; revert k; unfold pvec vk tv tessXbar t03 tpair e4 ind; decide
lemma pv13 : pvec (tessXbar t13) = ![1, 1, 0, 0, 1, 1, 0, 0] := by
  funext k; revert k; unfold pvec vk tv tessXbar t13 tpair e4 ind; decide
lemma pv23 : pvec (tessXbar t23) = ![1, 1, 1, 1, 0, 0, 0, 0] := by
  funext k; revert k; unfold pvec vk tv tessXbar t23 tpair e4 ind; decide

lemma pvec_coset (lam : BVec TPair) (y : BVec TVert)
    (hy : y - ∑ j, lam j • tessXbar j ∈ tesseract.SX) :
    ∃ c : ZMod 2, pvec y = fun k => lam t03 * ![1, 0, 1, 0, 1, 0, 1, 0] k +
      lam t13 * ![1, 1, 0, 0, 1, 1, 0, 0] k + lam t23 * ![1, 1, 1, 1, 0, 0, 0, 0] k + c := by
  set g := y - ∑ j, lam j • tessXbar j with hg
  have hyg : y = ∑ j, lam j • tessXbar j + g := by rw [hg]; abel
  refine ⟨pvec g 0, ?_⟩
  rw [hyg, pvec_add, pvec_SX g hy, pvec_sum, univ_tpair]
  rw [Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [pvec_smul, pv01, pv02, pv12, pv03, pv13, pv23, smul_zero, zero_add]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma exp_mod16 (K1 K2 : ℤ) (h : K1 % 16 = K2 % 16) :
    Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * I * (K1 : ℂ)) =
      Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * I * (K2 : ℂ)) := by
  obtain ⟨m, hm⟩ : (16 : ℤ) ∣ K1 - K2 := Int.ModEq.dvd h.symm
  have hK : (K1 : ℂ) = (K2 : ℂ) + 16 * (m : ℂ) := by
    have : K1 = K2 + 16 * m := by omega
    rw [this]; push_cast; ring
  rw [hK, mul_add, Complex.exp_add]
  have : ((Real.pi / 8 : ℝ) : ℂ) * I * (16 * (m : ℂ)) = (m : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma exp_ccz (K : ℤ) (l : ℕ) (hl : l ≤ 1) (h : K % 16 = 8 * (l : ℤ) % 16) :
    Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * I * (K : ℂ)) = (-1 : ℂ) ^ l := by
  rw [exp_mod16 K (8 * l) h]
  interval_cases l
  · simp
  · have : ((Real.pi / 8 : ℝ) : ℂ) * I * ((8 * ((1 : ℕ) : ℤ) : ℤ) : ℂ) = Real.pi * I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]; simp

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma add_self_bvec (g : BVec ι) : g + g = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero (g i)

lemma pauliX_mulVec (g : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliX g *ᵥ ψ) x = ψ (x + g) := by
  simp only [pauliX, mulVec, dotProduct, Matrix.of_apply]
  have hgg : g + g = 0 := add_self_bvec g
  have : ∀ y : BVec ι, (x = y + g) ↔ (y = x + g) := by
    intro y
    constructor
    · intro h; rw [h, add_assoc, hgg, add_zero]
    · intro h; rw [h, add_assoc, hgg, add_zero]
  simp_rw [this]
  simp

lemma pauliZ_mulVec (h : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliZ h *ᵥ ψ) x = (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x := by
  simp [pauliZ, mulVec_diagonal]

lemma mem_codeSpace (C : CSSCode ι) (ψ : Vec ι) :
    ψ ∈ codeSpace C ↔ (∀ g ∈ C.SX, pauliX g *ᵥ ψ = ψ) ∧ (∀ h ∈ C.SZ, pauliZ h *ᵥ ψ = ψ) := by
  simp [codeSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma codeSpace_supp (C : CSSCode ι) {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {x : BVec ι}
    (hx : x ∉ perp C.SZ) : ψ x = 0 := by
  rw [mem_perp] at hx
  push Not at hx
  obtain ⟨h, hh, hne⟩ := hx
  have h1 : h ⬝ᵥ x = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hne
  have := congrFun (((mem_codeSpace C ψ).1 hψ).2 h hh) x
  rw [pauliZ_mulVec, h1] at this
  have h2 : ((1 : ZMod 2)).val = 1 := rfl
  rw [h2, pow_one] at this
  linear_combination -this / 2

lemma diag_preserves (C : CSSCode ι) (D : BVec ι → ℂ)
    (hD : ∀ x ∈ perp C.SZ, ∀ g ∈ C.SX, D (x + g) = D x) :
    PreservesCode C (Matrix.diagonal D) := by
  intro ψ hψ
  have hψ' := hψ
  rw [mem_codeSpace] at hψ' ⊢
  obtain ⟨hX, hZ⟩ := hψ'
  constructor
  · intro g hg
    funext x
    rw [pauliX_mulVec, mulVec_diagonal, mulVec_diagonal]
    have hinv : ψ (x + g) = ψ x := by rw [← pauliX_mulVec g ψ x, hX g hg]
    rw [hinv]
    by_cases hx : x ∈ perp C.SZ
    · rw [hD x hx g hg]
    · rw [codeSpace_supp C hψ hx, mul_zero, mul_zero]
  · intro h hh
    funext x
    rw [pauliZ_mulVec, mulVec_diagonal]
    have := congrFun (hZ h hh) x
    rw [pauliZ_mulVec] at this
    calc (-1 : ℂ) ^ (h ⬝ᵥ x).val * (D x * ψ x) = D x * ((-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x) := by
          ring
      _ = D x * ψ x := by rw [this]

end General

lemma val_le_one (a : ZMod 2) : a.val ≤ 1 := by
  revert a; decide

lemma preserves : PreservesCode tesseract tessTLayer := by
  rw [layer_diag]
  apply diag_preserves
  intro x hx g hg
  apply exp_mod16
  rw [Kf_eq, Kf_eq, pvec_add, pvec_SX g hg, Kp_eq8, Kp_eq8]
  obtain ⟨c0, c1, c2, c3⟩ := perp_constraints x hx
  simp only [Pi.add_apply]
  exact Kp8_shift _ _ _ _ _ _ _ _ _ c0 c1 c2 c3

lemma action : ImplementsUpToPhase tesseract tessXbar tessTLayer tessCCZ := by
  refine ⟨1, by simp, fun lam => ?_⟩
  rw [one_smul, layer_diag]
  funext y
  rw [Matrix.mulVec_diagonal, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, tessCCZ, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold logicalState
  split_ifs with h
  · rw [mul_one, mul_one]
    obtain ⟨c, hc⟩ := pvec_coset lam y h
    apply exp_ccz _ _ (val_le_one _)
    rw [Kf_eq, Kp_eq8, hc]
    simp only [Matrix.cons_val, Fin.isValue, mul_one, mul_zero, zero_add, add_zero]
    exact Kp8_ccz _ _ _ _
  · simp

end TessAux

open TessAux in
/-- Tesseract non-Clifford layer (Sec. II, p. 3). The layer applying `T(L)` or `T(L)†` to each
joining pair `L = {x, x + e₄}` according as `x₁ + x₂ + x₃` is even or odd preserves the tesseract
code and, up to a global phase, multiplies the codeword in which logical qubit `I` holds `λ_I`
by `(-1)^{λ₁₄ λ₂₄ λ₃₄}`: it implements exactly `CCZ_{14,24,34}` in the basis of Eq. (2), with no
Clifford remainder. -/
theorem solution :
    PreservesCode tesseract tessTLayer ∧
    ImplementsUpToPhase tesseract tessXbar tessTLayer tessCCZ :=
  ⟨preserves, action⟩
