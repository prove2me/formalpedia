-- Prove2me | solution 1 for LindbladTolerant.Testing.PHI.flagged_hybrid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:36:00.024638+00:00
-- url     : https://prove2.me/submissions/e53b7c0b-e30a-48d0-b311-3094307b8531

import Definitions.hex_69.hex_6f.Def_LindbladTolerant_Testing_algorithm
set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators Matrix
namespace LindbladTolerant.Testing.PHI
set_option linter.unusedSectionVars false
open LindbladTolerant.Testing Matrix
section Slot
variable {α V : Type*} [DecidableEq α] [AddCommGroup V] [Module ℝ V]
def SlotLin (c : α) (F : (α → V) → ℝ) : Prop :=
  ∀ (ρ : α → V) (a b : ℝ) (x y : V),
    F (Function.update ρ c (a • x + b • y)) =
      a * F (Function.update ρ c x) + b * F (Function.update ρ c y)
def Indep (c : α) (F : (α → V) → ℝ) : Prop :=
  ∀ (ρ : α → V) (x : V), F (Function.update ρ c x) = F ρ
def LinR (φ : V → ℝ) : Prop := ∀ (a b : ℝ) (x y : V), φ (a • x + b • y) = a * φ x + b * φ y
lemma SlotLin.congr {c : α} {F G : (α → V) → ℝ} (hFG : ∀ ρ, F ρ = G ρ) (h : SlotLin c G) :
    SlotLin c F := by
  intro ρ a b x y; simp only [hFG]; exact h ρ a b x y
lemma Indep.congr {c : α} {F G : (α → V) → ℝ} (hFG : ∀ ρ, F ρ = G ρ) (h : Indep c G) :
    Indep c F := by
  intro ρ x; simp only [hFG]; exact h ρ x
lemma SlotLin.mul_left {c : α} {F G : (α → V) → ℝ} (hF : Indep c F) (hG : SlotLin c G) :
    SlotLin c (fun ρ => F ρ * G ρ) := by
  intro ρ a b x y
  simp only
  rw [hG ρ a b x y, hF ρ (a • x + b • y), hF ρ x, hF ρ y]; ring
lemma SlotLin.mul_right {c : α} {F G : (α → V) → ℝ} (hF : SlotLin c F) (hG : Indep c G) :
    SlotLin c (fun ρ => F ρ * G ρ) := by
  intro ρ a b x y
  simp only
  rw [hF ρ a b x y, hG ρ (a • x + b • y), hG ρ x, hG ρ y]; ring
lemma SlotLin.sum {c : α} {ι : Type*} (s : Finset ι) (F : ι → (α → V) → ℝ)
    (h : ∀ i ∈ s, SlotLin c (F i)) : SlotLin c (fun ρ => ∑ i ∈ s, F i ρ) := by
  intro ρ a b x y
  simp only
  rw [Finset.sum_congr rfl (fun i hi => h i hi ρ a b x y), Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum]
lemma Indep.mul {c : α} {F G : (α → V) → ℝ} (hF : Indep c F) (hG : Indep c G) :
    Indep c (fun ρ => F ρ * G ρ) := by
  intro ρ x; simp only [hF ρ x, hG ρ x]
lemma Indep.prod {c : α} {ι : Type*} (s : Finset ι) (F : ι → (α → V) → ℝ)
    (h : ∀ i ∈ s, Indep c (F i)) : Indep c (fun ρ => ∏ i ∈ s, F i ρ) := by
  intro ρ x
  exact Finset.prod_congr rfl (fun i hi => h i hi ρ x)
lemma Indep.sum {c : α} {ι : Type*} (s : Finset ι) (F : ι → (α → V) → ℝ)
    (h : ∀ i ∈ s, Indep c (F i)) : Indep c (fun ρ => ∑ i ∈ s, F i ρ) := by
  intro ρ x
  exact Finset.sum_congr rfl (fun i hi => h i hi ρ x)
lemma indep_const (c : α) (K : ℝ) : Indep (V := V) c (fun _ => K) := fun _ _ => rfl
lemma SlotLin.prod {c : α} {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → (α → V) → ℝ)
    (j0 : ι) (hj0 : j0 ∈ s) (h0 : SlotLin c (F j0)) (h : ∀ j ∈ s, j ≠ j0 → Indep c (F j)) :
    SlotLin c (fun ρ => ∏ j ∈ s, F j ρ) := by
  have e : ∀ ρ, ∏ j ∈ s, F j ρ = F j0 ρ * ∏ j ∈ s.erase j0, F j ρ :=
    fun ρ => (Finset.mul_prod_erase s _ hj0).symm
  exact SlotLin.congr e (SlotLin.mul_right h0 (Indep.prod _ _ (fun j hj =>
    h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))))
lemma slotLin_apply (φ : V → ℝ) (hφ : LinR φ) (c : α) : SlotLin c (fun ρ => φ (ρ c)) := by
  intro ρ a b x y; simp only [Function.update_self]; exact hφ a b x y
lemma indep_apply (φ : V → ℝ) {c c' : α} (h : c' ≠ c) : Indep c (fun ρ => φ (ρ c')) := by
  intro ρ x; simp only [Function.update_of_ne h]
lemma slotLin_bil (β : V → V → ℝ) (h1 : ∀ z, LinR (fun x => β x z))
    (h2 : ∀ z, LinR (fun x => β z x)) {c c' : α} (hne : c ≠ c') :
    SlotLin c (fun ρ => β (ρ c) (ρ c')) ∧ SlotLin c' (fun ρ => β (ρ c) (ρ c')) := by
  constructor
  · intro ρ a b x y
    simp only [Function.update_self, Function.update_of_ne hne.symm]
    exact h1 _ a b x y
  · intro ρ a b x y
    simp only [Function.update_self, Function.update_of_ne hne]
    exact h2 _ a b x y
lemma indep_bil (β : V → V → ℝ) {c c' d : α} (h1 : c ≠ d) (h2 : c' ≠ d) :
    Indep d (fun ρ => β (ρ c) (ρ c')) := by
  intro ρ x; simp only [Function.update_of_ne h1, Function.update_of_ne h2]
section Comp
variable {β W : Type*} [DecidableEq β] [AddCommGroup W] [Module ℝ W]
lemma SlotLin.comp {F : (β → V) → ℝ} {c : β} (hF : SlotLin c F) (π : W → V)
    (hπ : ∀ (a b : ℝ) (x y : W), π (a • x + b • y) = a • π x + b • π y)
    (e : β → α) (he : Function.Injective e) :
    SlotLin (e c) (fun ω : α → W => F (fun c' => π (ω (e c')))) := by
  have key : ∀ (ω : α → W) (z : W), (fun c' => π (Function.update ω (e c) z (e c'))) =
      Function.update (fun c' => π (ω (e c'))) c (π z) := by
    intro ω z; funext c'
    by_cases h : c' = c
    · subst h; simp
    · rw [Function.update_of_ne (he.ne h), Function.update_of_ne h]
  intro ω a b x y
  simp only
  rw [key, key, key, hπ]
  exact hF _ a b _ _
lemma Indep.comp (F : (β → V) → ℝ) (π : W → V) (e : β → α) {i : α} (h : ∀ c, e c ≠ i) :
    Indep i (fun ω : α → W => F (fun c' => π (ω (e c')))) := by
  intro ω z
  simp only
  congr 1; funext c'; rw [Function.update_of_ne (h c')]
end Comp
end Slot
section Hybrid
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def IsStateW (w : ℝ × Matrix ι ι ℂ) : Prop :=
  0 ≤ w.1 ∧ w.2.PosSemidef ∧ w.1 + w.2.trace.re = 1
lemma trace_cfc' (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (f : ℝ → ℝ) :
    (cfc f X).trace = ∑ i, ((f (hX.eigenvalues i) : ℝ) : ℂ) := by
  rw [hX.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  simp
lemma tn_herm' (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    QAlgorithms.traceNorm X = ∑ i, |hX.eigenvalues i| := by
  unfold QAlgorithms.traceNorm
  have h2 : Xᴴ * X = X ^ 2 := by rw [hX.eq, sq]
  rw [h2, ← cfc_comp_pow (R := ℝ) Real.sqrt 2 X (Real.continuous_sqrt.continuousOn)
    (show IsSelfAdjoint X from hX), trace_cfc' X hX, Complex.re_sum]
  simp [Real.sqrt_sq_eq_abs]
lemma spec_sum (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    X = ∑ k, hX.eigenvalues k • vecMulVec (fun i => (hX.eigenvectorUnitary : Matrix ι ι ℂ) i k)
      (star fun i => (hX.eigenvectorUnitary : Matrix ι ι ℂ) i k) := by
  have hs : X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix ι ι ℂ) := by
    conv_lhs => rw [hX.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  conv_lhs => rw [hs]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, Matrix.star_apply, Pi.star_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true, Complex.real_smul]
  ring
lemma vecMulVec_col_state (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (k : ι) :
    IsStateW ((0 : ℝ), vecMulVec (fun i => (hX.eigenvectorUnitary : Matrix ι ι ℂ) i k)
      (star fun i => (hX.eigenvectorUnitary : Matrix ι ι ℂ) i k)) := by
  refine ⟨le_rfl, posSemidef_vecMulVec_self_star _, ?_⟩
  have h := congrFun (congrFun (Unitary.coe_star_mul_self hX.eigenvectorUnitary) k) k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  simp only [zero_add, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
  rw [show ∑ i, (hX.eigenvectorUnitary : Matrix ι ι ℂ) i k *
      star ((hX.eigenvectorUnitary : Matrix ι ι ℂ) i k) =
      ∑ i, star ((hX.eigenvectorUnitary : Matrix ι ι ℂ) i k) *
        (hX.eigenvectorUnitary : Matrix ι ι ℂ) i k from
      Finset.sum_congr rfl (fun i _ => mul_comm _ _), h]
  simp
lemma state_update {α : Type*} [DecidableEq α] (ω : α → ℝ × Matrix ι ι ℂ)
    (hω : ∀ j, IsStateW (ω j)) (i : α) (w : ℝ × Matrix ι ι ℂ) (hw : IsStateW w) :
    ∀ j, IsStateW (Function.update ω i w j) := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hw
  · rw [Function.update_of_ne h]; exact hω j
lemma one_slot {α : Type*} [DecidableEq α] (F : (α → ℝ × Matrix ι ι ℂ) → ℝ) (i : α)
    (hF : SlotLin i F) (h01 : ∀ ω, (∀ j, IsStateW (ω j)) → 0 ≤ F ω ∧ F ω ≤ 1)
    (ω : α → ℝ × Matrix ι ι ℂ) (hω : ∀ j, IsStateW (ω j)) (u v : ℝ × Matrix ι ι ℂ)
    (hu : IsStateW u) (hv : IsStateW v) :
    |F (Function.update ω i u) - F (Function.update ω i v)| ≤
      QAlgorithms.traceNorm (u.2 - v.2) := by
  have hX : (u.2 - v.2).IsHermitian := hu.2.1.1.sub hv.2.1.1
  set X := u.2 - v.2 with hXdef
  set P : ι → Matrix ι ι ℂ := fun k => vecMulVec
    (fun i => (hX.eigenvectorUnitary : Matrix ι ι ℂ) i k)
    (star fun i => (hX.eigenvectorUnitary : Matrix ι ι ℂ) i k) with hPdef
  have hP : ∀ k, IsStateW ((0 : ℝ), P k) := fun k => vecMulVec_col_state X hX k
  have h10 : IsStateW ((1 : ℝ), (0 : Matrix ι ι ℂ)) :=
    ⟨zero_le_one, PosSemidef.zero, by simp⟩
  have hspec : X = ∑ k, hX.eigenvalues k • P k := spec_sum X hX
  have htr : X.trace.re = ∑ k, hX.eigenvalues k := by
    rw [hX.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
  have hdec : u = v + ∑ k, hX.eigenvalues k • (((0 : ℝ), P k) - ((1 : ℝ), (0 : Matrix ι ι ℂ))) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      have h1 := hu.2.2; have h2 := hv.2.2
      have h3 : X.trace.re = u.2.trace.re - v.2.trace.re := by
        rw [hXdef, Matrix.trace_sub, Complex.sub_re]
      have : ∑ k, hX.eigenvalues k * (0 - 1) = -∑ k, hX.eigenvalues k := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [this, ← htr]; linarith
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Prod.snd_sub, sub_zero]
      rw [← hspec, hXdef]; abel
  let ℓ : (ℝ × Matrix ι ι ℂ) → ℝ := fun w => F (Function.update ω i w)
  have hadd : ∀ x y, ℓ (x + y) = ℓ x + ℓ y := fun x y => by
    have := hF ω 1 1 x y; simpa [ℓ] using this
  have hsmul : ∀ (r : ℝ) x, ℓ (r • x) = r * ℓ x := fun r x => by
    have := hF ω r 0 x x; simpa [ℓ] using this
  let L : (ℝ × Matrix ι ι ℂ) →ₗ[ℝ] ℝ :=
    { toFun := ℓ, map_add' := hadd, map_smul' := fun r x => by simpa using hsmul r x }
  have hLu : ℓ u - ℓ v = ∑ k, hX.eigenvalues k * (ℓ ((0 : ℝ), P k) - ℓ ((1 : ℝ), 0)) := by
    have e1 : ℓ u = L u := rfl
    have e2 : ∀ w, L w = ℓ w := fun w => rfl
    rw [e1, hdec, map_add, map_sum]
    simp only [map_smul, map_sub, smul_eq_mul]
    simp only [e2, mul_sub]
    ring
  have hb : ∀ w, IsStateW w → 0 ≤ ℓ w ∧ ℓ w ≤ 1 := fun w hw => h01 _ (state_update ω hω i w hw)
  show |ℓ u - ℓ v| ≤ _
  rw [hLu, tn_herm' X hX]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [abs_mul]
  have h1 := hb _ (hP k); have h2 := hb _ h10
  have : |ℓ ((0 : ℝ), P k) - ℓ ((1 : ℝ), 0)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |hX.eigenvalues k| * |ℓ ((0 : ℝ), P k) - ℓ ((1 : ℝ), 0)| ≤ |hX.eigenvalues k| * 1 :=
        mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = |hX.eigenvalues k| := mul_one _
lemma hybrid {M : ℕ} (F : (Fin M → ℝ × Matrix ι ι ℂ) → ℝ) (hF : ∀ i, SlotLin i F)
    (h01 : ∀ ω, (∀ j, IsStateW (ω j)) → 0 ≤ F ω ∧ F ω ≤ 1)
    (u v : ℝ × Matrix ι ι ℂ) (hu : IsStateW u) (hv : IsStateW v) :
    |F (fun _ => u) - F (fun _ => v)| ≤ M * QAlgorithms.traceNorm (u.2 - v.2) := by
  set T := QAlgorithms.traceNorm (u.2 - v.2)
  let H : ℕ → Fin M → ℝ × Matrix ι ι ℂ := fun j i => if (i : ℕ) < j then u else v
  have hH : ∀ j, ∀ i, IsStateW (H j i) := by
    intro j i; simp only [H]; split_ifs
    · exact hu
    · exact hv
  have step : ∀ j (hj : j < M), H (j+1) = Function.update (H j) ⟨j, hj⟩ u ∧
      H j = Function.update (H j) ⟨j, hj⟩ v := by
    intro j hj
    constructor <;> funext i <;> by_cases h : i = ⟨j, hj⟩
    · subst h; simp [H]
    · rw [Function.update_of_ne h]
      have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
      simp only [H]
      by_cases h1 : (i : ℕ) < j
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
    · subst h; simp [H]
    · rw [Function.update_of_ne h]
  have key : ∀ j, j ≤ M → |F (H j) - F (H 0)| ≤ j * T := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := one_slot F ⟨j, hj⟩ (hF _) h01 (H j) (hH j) u v hu hv
      rw [← (step j hj).1, ← (step j hj).2] at h1
      have h2 := ih (by omega)
      have h3 : |F (H (j+1)) - F (H 0)| ≤ |F (H (j+1)) - F (H j)| + |F (H j) - F (H 0)| :=
        abs_sub_le _ _ _
      push_cast
      linarith
  have h0 : H 0 = fun _ => v := by funext i; simp [H]
  have hM : H M = fun _ => u := by funext i; simp [H, i.2]
  have := key M le_rfl
  rwa [h0, hM] at this
end Hybrid
end LindbladTolerant.Testing.PHI
namespace LindbladTolerant.Testing.PHI
set_option linter.unusedSectionVars false
open LindbladTolerant.Testing Matrix
section PSD
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
lemma tr_gram_nonneg (B : Matrix κ ι ℂ) (σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) :
    0 ≤ ((Bᴴ * B) * σ).trace.re := by
  have h := (hσ.mul_mul_conjTranspose_same B).trace_nonneg
  have e : ((Bᴴ * B) * σ).trace = (B * σ * Bᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [e]
  exact (Complex.le_def.mp h).1
lemma tr_proj_nonneg [DecidableEq ι] (E σ : Matrix ι ι ℂ) (hE : Eᴴ = E) (hEE : E * E = E)
    (hσ : σ.PosSemidef) : 0 ≤ (E * σ).trace.re := by
  have : E = Eᴴ * E := by rw [hE, hEE]
  rw [this]
  exact tr_gram_nonneg E σ hσ
lemma herm_trace_im [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) : X.trace.im = 0 := by
  simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have := hX.apply i i
  exact Complex.conj_eq_iff_im.mp this
end PSD
lemma prodForm {m : ℕ} (e : Fin m → Matrix Bool Bool ℂ) (he : ∀ i, (e i)ᴴ = e i)
    (hee : ∀ i, e i * e i = e i) :
    (Matrix.of (fun x y : Fin m → Bool => ∏ i, e i (x i) (y i)))ᴴ =
        Matrix.of (fun x y : Fin m → Bool => ∏ i, e i (x i) (y i)) ∧
      Matrix.of (fun x y : Fin m → Bool => ∏ i, e i (x i) (y i)) *
        Matrix.of (fun x y : Fin m → Bool => ∏ i, e i (x i) (y i)) =
        Matrix.of (fun x y : Fin m → Bool => ∏ i, e i (x i) (y i)) := by
  constructor
  · ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := congrFun (congrFun (he i) (x i)) (y i)
    rw [Matrix.conjTranspose_apply] at this
    exact this
  · ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h1 : ∀ z : Fin m → Bool, (∏ i, e i (x i) (z i)) * (∏ i, e i (z i) (y i)) =
        ∏ i, (e i (x i) (z i) * e i (z i) (y i)) := fun z => by
      rw [Finset.prod_mul_distrib]
    simp only [h1]
    rw [← Fintype.prod_sum (fun i b => e i (x i) b * e i b (y i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := congrFun (congrFun (hee i) (x i)) (y i)
    rw [Matrix.mul_apply] at this
    exact this
lemma site (c : Fin 3) (sb : Bool) :
    (Matrix.of (fun a b : Bool => ((if a = b then (1:ℂ) else 0) +
      (sign sb : ℂ) * onePauli ⟨c.val+1, by omega⟩ a b) / 2))ᴴ =
      Matrix.of (fun a b : Bool => ((if a = b then (1:ℂ) else 0) +
      (sign sb : ℂ) * onePauli ⟨c.val+1, by omega⟩ a b) / 2) ∧
    Matrix.of (fun a b : Bool => ((if a = b then (1:ℂ) else 0) +
      (sign sb : ℂ) * onePauli ⟨c.val+1, by omega⟩ a b) / 2) *
    Matrix.of (fun a b : Bool => ((if a = b then (1:ℂ) else 0) +
      (sign sb : ℂ) * onePauli ⟨c.val+1, by omega⟩ a b) / 2) =
      Matrix.of (fun a b : Bool => ((if a = b then (1:ℂ) else 0) +
      (sign sb : ℂ) * onePauli ⟨c.val+1, by omega⟩ a b) / 2) := by
  fin_cases c <;> cases sb <;> constructor <;> ext a b <;> cases a <;> cases b <;>
    simp [onePauli, sign, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    ring_nf <;> simp [Complex.ext_iff] <;> norm_num
variable {n : ℕ}
lemma bellWeight_nonneg (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef) (p : Pauli n) :
    0 ≤ bellWeight σ p := by
  unfold bellWeight
  set v := ket (pauliMatrix p)
  have : outer v v = (Matrix.of (fun (_ : Unit) j => star (v j)))ᴴ *
      Matrix.of (fun (_ : Unit) j => star (v j)) := by
    ext i j
    simp [outer, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [this]
  exact tr_gram_nonneg _ σ hσ
lemma swap_herm {I : Type*} [Fintype I] [DecidableEq I] :
    (swapMatrix : Op (I × I))ᴴ = swapMatrix := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [swapMatrix, Matrix.conjTranspose_apply]
  by_cases h : a = d ∧ b = c
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬ (c = b ∧ d = a) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']
lemma swap_sq {I : Type*} [Fintype I] [DecidableEq I] :
    (swapMatrix : Op (I × I)) * swapMatrix = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, a)]
  · simp only [swapMatrix, Matrix.one_apply, Prod.mk.injEq, and_self, if_true, one_mul]
    by_cases h : b = d ∧ a = c
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : ¬ (a = c ∧ b = d) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']
  · intro ⟨x, y⟩ _ hne
    have : ¬ (a = y ∧ b = x) := by
      rintro ⟨rfl, rfl⟩; exact hne rfl
    simp [swapMatrix, this]
  · simp
def swap2 (ρ τ : Op (Qubits n × Qubits n)) (b : Bool) : ℝ :=
  (((1/2 : ℂ) • (1 + (sign b : ℂ) • swapMatrix)) * Matrix.kronecker ρ τ).trace.re
lemma swap2_nonneg (ρ τ : Op (Qubits n × Qubits n)) (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef)
    (b : Bool) : 0 ≤ swap2 ρ τ b := by
  unfold swap2
  have hk : (Matrix.kronecker ρ τ).PosSemidef := hρ.kronecker hτ
  apply tr_proj_nonneg _ _ _ _ hk
  · cases b <;> simp [sign, Matrix.conjTranspose_add, swap_herm]
  · have hS := swap_sq (I := Qubits n × Qubits n)
    cases b <;>
      simp only [sign, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hS, smul_add, smul_smul, Bool.false_eq_true, if_true,
        if_false] <;> push_cast <;> module
lemma traceSystem_psd {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (σ : Op (I × J)) (hσ : σ.PosSemidef) : (traceSystem σ).PosSemidef := by
  have : traceSystem σ = ∑ a : I, σ.submatrix (fun i => (a, i)) (fun i => (a, i)) := by
    ext i j
    simp [traceSystem, Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ fun a _ => hσ.submatrix _
lemma recordEffect_eq (s : Finset (Fin n)) (r : ProductRecord n) :
    recordEffect s r = Matrix.of (fun x y : Fin n → Bool => ∏ i,
      (Matrix.of (fun a b : Bool =>
      if i ∈ s then ((if a = b then (1:ℂ) else 0) +
        (sign (r.2 i) : ℂ) * onePauli ⟨(r.1 i).val+1, by omega⟩ a b) / 2
      else if a = b then 1 else 0)) (x i) (y i)) := by
  ext x y; rfl
lemma recordWeight_nonneg (σ : Op (Qubits n × Qubits n)) (hσ : σ.PosSemidef)
    (s : Finset (Fin n)) (r : ProductRecord n) : 0 ≤ recordWeight σ s r := by
  unfold recordWeight
  split_ifs
  · refine mul_nonneg (by positivity) ?_
    let e : Fin n → Matrix Bool Bool ℂ := fun i => Matrix.of (fun a b : Bool =>
      if i ∈ s then ((if a = b then (1:ℂ) else 0) +
        (sign (r.2 i) : ℂ) * onePauli ⟨(r.1 i).val+1, by omega⟩ a b) / 2
      else if a = b then 1 else 0)
    have hE : recordEffect s r = Matrix.of (fun x y : Fin n → Bool => ∏ i, e i (x i) (y i)) :=
      recordEffect_eq s r
    have he : ∀ i, (e i)ᴴ = e i ∧ e i * e i = e i := by
      intro i
      by_cases hi : i ∈ s
      · have := site (r.1 i) (r.2 i)
        simp only [e, hi, if_true]
        exact this
      · have : e i = 1 := by
          ext a b; simp [e, hi, Matrix.one_apply]
        rw [this]; simp
    obtain ⟨h1, h2⟩ := prodForm e (fun i => (he i).1) (fun i => (he i).2)
    rw [hE]
    exact tr_proj_nonneg _ _ h1 h2 (traceSystem_psd σ hσ)
  · exact le_rfl
lemma linR_reTr {I : Type*} [Fintype I] (A : Matrix I I ℂ) :
    LinR (fun x : Matrix I I ℂ => (A * x).trace.re) := by
  intro a b x y
  simp [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul]
lemma traceSystem_lin {I J : Type*} [Fintype I] [Fintype J] (a b : ℝ) (x y : Op (I × J)) :
    traceSystem (a • x + b • y) = a • traceSystem x + b • traceSystem y := by
  ext i j
  simp [traceSystem, Finset.sum_add_distrib, Finset.smul_sum]
lemma linR_bell (p : Pauli n) : LinR (fun σ : Op (Qubits n × Qubits n) => bellWeight σ p) :=
  linR_reTr _
lemma linR_record (s : Finset (Fin n)) (r : ProductRecord n) :
    LinR (fun σ : Op (Qubits n × Qubits n) => recordWeight σ s r) := by
  intro a b x y
  unfold recordWeight
  split_ifs
  · simp only
    rw [traceSystem_lin]
    have := linR_reTr (recordEffect s r) a b (traceSystem x) (traceSystem y)
    simp only at this
    rw [this]; ring
  · ring
lemma linR_swap_left (τ : Op (Qubits n × Qubits n)) (b : Bool) :
    LinR (fun ρ : Op (Qubits n × Qubits n) => swap2 ρ τ b) := by
  intro a c x y
  unfold swap2
  simp only
  have hk : Matrix.kronecker (a • x + c • y) τ = a • Matrix.kronecker x τ + c • Matrix.kronecker y τ := by
    ext i j; simp [Matrix.kronecker, Matrix.kroneckerMap_apply]; ring
  rw [hk]
  exact linR_reTr _ a c _ _
lemma linR_swap_right (ρ : Op (Qubits n × Qubits n)) (b : Bool) :
    LinR (fun τ : Op (Qubits n × Qubits n) => swap2 ρ τ b) := by
  intro a c x y
  unfold swap2
  simp only
  have hk : Matrix.kronecker ρ (a • x + c • y) = a • Matrix.kronecker ρ x + c • Matrix.kronecker ρ y := by
    ext i j; simp [Matrix.kronecker, Matrix.kroneckerMap_apply]; ring
  rw [hk]
  exact linR_reTr _ a c _ _
abbrev Cp (k : ℕ) (δ : ℝ) :=
  Fin (discoveryCount k δ) ⊕ (Fin (recordCount k δ) ⊕ (Fin (swapCount δ) × Bool))
lemma card_Cp (k : ℕ) (δ : ℝ) : Fintype.card (Cp k δ) = copyCount k δ := by
  simp [Cp, copyCount, Fintype.card_sum, Fintype.card_prod]
  ring
def estML (k : ℕ) (δ : ℝ) (x : EstimatorSample n k δ) (ρ : Cp k δ → Op (Qubits n × Qubits n)) : ℝ :=
  (∏ j, bellWeight (ρ (Sum.inl j)) (x.1 j)) *
  (∏ j, recordWeight (ρ (Sum.inr (Sum.inl j))) (discoveredSupport x.1) (x.2.1 j)) *
  ∏ j, swap2 (ρ (Sum.inr (Sum.inr (j, false)))) (ρ (Sum.inr (Sum.inr (j, true)))) (x.2.2 j)
lemma estML_const (k : ℕ) (δ : ℝ) (x : EstimatorSample n k δ) (σ : Op (Qubits n × Qubits n)) :
    estML k δ x (fun _ => σ) = estimatorWeight σ k δ x := rfl
lemma estML_nonneg (k : ℕ) (δ : ℝ) (x : EstimatorSample n k δ)
    (ρ : Cp k δ → Op (Qubits n × Qubits n)) (hρ : ∀ c, (ρ c).PosSemidef) :
    0 ≤ estML k δ x ρ := by
  unfold estML
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact Finset.prod_nonneg fun j _ => bellWeight_nonneg _ (hρ _) _
  · exact Finset.prod_nonneg fun j _ => recordWeight_nonneg _ (hρ _) _ _
  · exact Finset.prod_nonneg fun j _ => swap2_nonneg _ _ (hρ _) (hρ _) _
lemma estML_slotLin (k : ℕ) (δ : ℝ) (x : EstimatorSample n k δ) (c : Cp k δ) :
    SlotLin c (estML k δ x) := by
  have e : ∀ ρ, estML k δ x ρ =
      ((∏ j ∈ Finset.univ, (fun j (ρ : Cp k δ → Op (Qubits n × Qubits n)) =>
          bellWeight (ρ (Sum.inl j)) (x.1 j)) j ρ) *
       (∏ j ∈ Finset.univ, (fun j (ρ : Cp k δ → Op (Qubits n × Qubits n)) =>
          recordWeight (ρ (Sum.inr (Sum.inl j))) (discoveredSupport x.1) (x.2.1 j)) j ρ)) *
       (∏ j ∈ Finset.univ, (fun j (ρ : Cp k δ → Op (Qubits n × Qubits n)) =>
          swap2 (ρ (Sum.inr (Sum.inr (j, false)))) (ρ (Sum.inr (Sum.inr (j, true))))
            (x.2.2 j)) j ρ) := fun ρ => rfl
  refine SlotLin.congr e ?_
  rcases c with j0 | j0 | ⟨j0, b0⟩
  · refine SlotLin.mul_right (SlotLin.mul_right ?_ ?_) ?_
    · refine SlotLin.prod _ _ j0 (Finset.mem_univ _)
        (slotLin_apply (fun σ => bellWeight σ (x.1 j0)) (linR_bell _) _) ?_
      intro j _ hj
      exact indep_apply (fun σ => bellWeight σ (x.1 j)) (by simpa using hj)
    · exact Indep.prod _ _ fun j _ => indep_apply (fun σ => recordWeight σ _ (x.2.1 j)) (by simp)
    · exact Indep.prod _ _ fun j _ => indep_bil (fun ρ τ => swap2 ρ τ (x.2.2 j)) (by simp) (by simp)
  · refine SlotLin.mul_right (SlotLin.mul_left ?_ ?_) ?_
    · exact Indep.prod _ _ fun j _ => indep_apply (fun σ => bellWeight σ (x.1 j)) (by simp)
    · refine SlotLin.prod _ _ j0 (Finset.mem_univ _)
        (slotLin_apply (fun σ => recordWeight σ _ (x.2.1 j0)) (linR_record _ _) _) ?_
      intro j _ hj
      exact indep_apply (fun σ => recordWeight σ _ (x.2.1 j)) (by simpa using hj)
    · exact Indep.prod _ _ fun j _ => indep_bil (fun ρ τ => swap2 ρ τ (x.2.2 j)) (by simp) (by simp)
  · refine SlotLin.mul_left (Indep.mul ?_ ?_) ?_
    · exact Indep.prod _ _ fun j _ => indep_apply (fun σ => bellWeight σ (x.1 j)) (by simp)
    · exact Indep.prod _ _ fun j _ => indep_apply (fun σ => recordWeight σ _ (x.2.1 j)) (by simp)
    · have hbil := slotLin_bil (fun (ρ τ : Op (Qubits n × Qubits n)) => swap2 ρ τ (x.2.2 j0)) (fun z => linR_swap_left z _)
        (fun z => linR_swap_right z _)
        (c := (Sum.inr (Sum.inr (j0, false)) : Cp k δ)) (c' := Sum.inr (Sum.inr (j0, true)))
        (by simp)
      refine SlotLin.prod _ _ j0 (Finset.mem_univ _) ?_ ?_
      · cases b0
        · exact hbil.1
        · exact hbil.2
      · intro j _ hj
        exact indep_bil (fun ρ τ => swap2 ρ τ (x.2.2 j)) (by simp [hj]) (by simp [hj])
end LindbladTolerant.Testing.PHI
namespace LindbladTolerant.Testing.PHI
set_option linter.unusedSectionVars false
open LindbladTolerant.Testing Matrix
variable {n : ℕ}
lemma onePauli_complete (u v u' v' : Bool) :
    ∑ a : Fin 4, onePauli a u v * star (onePauli a u' v') =
      if u = u' ∧ v = v' then 2 else 0 := by
  cases u <;> cases v <;> cases u' <;> cases v' <;>
    simp [Fin.sum_univ_four, onePauli] <;> norm_num [Complex.ext_iff]
lemma pauli_complete (x y x' y' : Qubits n) :
    ∑ p : Pauli n, pauliMatrix p x y * star (pauliMatrix p x' y') =
      if x = x' ∧ y = y' then (2:ℂ)^n else 0 := by
  unfold pauliMatrix
  have h1 : ∀ p : Pauli n, (∏ i, onePauli (p i) (x i) (y i)) * star (∏ i, onePauli (p i) (x' i) (y' i)) =
      ∏ i, (onePauli (p i) (x i) (y i) * star (onePauli (p i) (x' i) (y' i))) := by
    intro p; rw [star_prod, ← Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun i a => onePauli a (x i) (y i) * star (onePauli a (x' i) (y' i)))]
  simp only [onePauli_complete]
  by_cases h : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    have : ∃ i, ¬ (x i = x' i ∧ y i = y' i) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
lemma card_qubits : (Fintype.card (Qubits n) : ℝ) = 2^n := by
  simp [Qubits]
lemma bell_sum_one :
    ∑ p : Pauli n, outer (ket (pauliMatrix p)) (ket (pauliMatrix p)) =
      (1 : Op (Qubits n × Qubits n)) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.sum_apply, outer, ket]
  have hs : ((Real.sqrt (Fintype.card (Qubits n) : ℝ) : ℂ)) *
      ((Real.sqrt (Fintype.card (Qubits n) : ℝ) : ℂ)) = (2:ℂ)^n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), card_qubits]; push_cast; ring
  have hs0 : ((Real.sqrt (Fintype.card (Qubits n) : ℝ) : ℂ)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs; exact (pow_ne_zero n (two_ne_zero)) hs.symm
  have e : ∀ p : Pauli n, pauliMatrix p x y / ((Real.sqrt (Fintype.card (Qubits n) : ℝ) : ℂ)) *
      star (pauliMatrix p x' y' / ((Real.sqrt (Fintype.card (Qubits n) : ℝ) : ℂ))) =
      (pauliMatrix p x y * star (pauliMatrix p x' y')) / (2:ℂ)^n := by
    intro p
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← hs]
    field_simp
  simp only [e]
  rw [← Finset.sum_div, pauli_complete, Matrix.one_apply]
  by_cases h : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h, if_neg (by simpa using h)]; simp
lemma bell_complete (σ : Op (Qubits n × Qubits n)) :
    ∑ p : Pauli n, bellWeight σ p = σ.trace.re := by
  unfold bellWeight
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, bell_sum_one, Matrix.one_mul]
lemma trace_traceSystem {I J : Type*} [Fintype I] [Fintype J] (σ : Op (I × J)) :
    (traceSystem σ).trace = σ.trace := by
  simp only [Matrix.trace, Matrix.diag, traceSystem, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
lemma record_site_sum (i : Fin n) (s : Finset (Fin n)) (u v : Bool) :
    ∑ w : Fin 3 × Bool, (if (i ∉ s → w.1 = 0 ∧ w.2 = false) then
      (if i ∈ s then ((if u = v then (1:ℂ) else 0) +
        (sign w.2 : ℂ) * onePauli ⟨w.1.val+1, by omega⟩ u v) / 2
      else if u = v then 1 else 0) else 0) =
      (if i ∈ s then (3:ℂ) else 1) * (if u = v then 1 else 0) := by
  by_cases hi : i ∈ s
  · simp only [hi, not_true_eq_false, false_imp_iff, if_true, Fintype.sum_prod_type,
      Fintype.sum_bool, sign, Fin.sum_univ_three]
    simp only [Bool.false_eq_true, if_false, if_true]
    push_cast
    ring
  · simp only [hi, not_false_eq_true, true_imp_iff, if_false, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_three]
    simp
lemma record_sum_effect (s : Finset (Fin n)) :
    ∑ r : ProductRecord n, (if (∀ i, i ∉ s → r.1 i = 0 ∧ r.2 i = false) then recordEffect s r
      else 0) = ((3:ℂ)^s.card) • (1 : Op (Qubits n)) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  set G : Fin n → Fin 3 × Bool → ℂ := fun i w =>
        if (i ∉ s → w.1 = 0 ∧ w.2 = false) then
        (if i ∈ s then ((if x i = y i then (1:ℂ) else 0) +
          (sign w.2 : ℂ) * onePauli ⟨w.1.val+1, by omega⟩ (x i) (y i)) / 2
        else if x i = y i then 1 else 0) else 0 with hG
  have e1 : ∀ r : ProductRecord n, (if (∀ i, i ∉ s → r.1 i = 0 ∧ r.2 i = false) then
      recordEffect s r else 0) x y = ∏ i, G i (r.1 i, r.2 i) := by
    intro r
    rw [hG]
    simp only
    rw [Finset.prod_ite_zero]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (fun i _ => h1 i) h2
    · exact absurd (fun i => h2 i (Finset.mem_univ i)) h1
    · rfl
  rw [Finset.sum_congr rfl (fun r _ => e1 r)]
  rw [show ∑ r : ProductRecord n, ∏ i, G i (r.1 i, r.2 i) =
      ∑ z : Fin n → Fin 3 × Bool, ∏ i, G i (z i) from
      Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 3) (fun _ => Bool)).symm
        _ _ (fun r => rfl)]
  rw [← Fintype.prod_sum]
  have hG' : ∀ i, ∑ w, G i w = (if i ∈ s then (3:ℂ) else 1) * (if x i = y i then 1 else 0) :=
    fun i => record_site_sum i s (x i) (y i)
  simp only [hG']
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    have : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
lemma record_complete (σ : Op (Qubits n × Qubits n)) (s : Finset (Fin n)) :
    ∑ r : ProductRecord n, recordWeight σ s r = σ.trace.re := by
  unfold recordWeight
  have e : ∀ r : ProductRecord n, (if (∀ i, i ∉ s → r.1 i = 0 ∧ r.2 i = false) then
      (3 : ℝ)^(-(s.card : ℤ)) * (recordEffect s r * traceSystem σ).trace.re else 0) =
      (3 : ℝ)^(-(s.card : ℤ)) * (((if (∀ i, i ∉ s → r.1 i = 0 ∧ r.2 i = false) then
        recordEffect s r else 0) * traceSystem σ).trace.re) := by
    intro r; split_ifs <;> simp
  simp only [e]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
    record_sum_effect, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_traceSystem,
    smul_eq_mul]
  have : ((3:ℂ)^s.card * σ.trace).re = (3:ℝ)^s.card * σ.trace.re := by
    rw [show ((3:ℂ)^s.card) = (((3:ℝ)^s.card : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [this, ← mul_assoc, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]
lemma swap_complete (ρ τ : Op (Qubits n × Qubits n)) (hρ : ρ.IsHermitian) (hτ : τ.IsHermitian) :
    ∑ b : Bool, swap2 ρ τ b = ρ.trace.re * τ.trace.re := by
  unfold swap2
  rw [Fintype.sum_bool, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul]
  have : ((1/2 : ℂ) • (1 + (sign true : ℂ) • swapMatrix) +
      (1/2 : ℂ) • (1 + (sign false : ℂ) • swapMatrix) : Op ((Qubits n × Qubits n) × (Qubits n × Qubits n))) = 1 := by
    simp only [sign, Bool.false_eq_true, if_true, if_false]
    push_cast
    module
  rw [this, Matrix.one_mul, show (Matrix.kronecker ρ τ).trace = ρ.trace * τ.trace from
    Matrix.trace_kronecker ρ τ, Complex.mul_re, herm_trace_im ρ hρ,
    herm_trace_im τ hτ]
  ring
lemma estML_sum (k : ℕ) (δ : ℝ) (ρ : Cp k δ → Op (Qubits n × Qubits n))
    (hρ : ∀ c, (ρ c).IsHermitian) :
    ∑ x : EstimatorSample n k δ, estML k δ x ρ = ∏ c, (ρ c).trace.re := by
  unfold estML
  simp only [Fintype.sum_prod_type]
  have hR : ∀ q : Fin (discoveryCount k δ) → Pauli n,
      ∑ r : Fin (recordCount k δ) → ProductRecord n,
        ∏ j, recordWeight (ρ (Sum.inr (Sum.inl j))) (discoveredSupport q) (r j) =
      ∏ j, (ρ (Sum.inr (Sum.inl j))).trace.re := by
    intro q
    rw [← Fintype.prod_sum (fun j r => recordWeight (ρ (Sum.inr (Sum.inl j))) (discoveredSupport q) r)]
    simp only [record_complete]
  have hS : ∑ bits : Fin (swapCount δ) → Bool,
      ∏ j, swap2 (ρ (Sum.inr (Sum.inr (j, false)))) (ρ (Sum.inr (Sum.inr (j, true)))) (bits j) =
      ∏ j, ((ρ (Sum.inr (Sum.inr (j, false)))).trace.re *
        (ρ (Sum.inr (Sum.inr (j, true)))).trace.re) := by
    rw [← Fintype.prod_sum (fun j b => swap2 (ρ (Sum.inr (Sum.inr (j, false))))
      (ρ (Sum.inr (Sum.inr (j, true)))) b)]
    simp only [swap_complete _ _ (hρ _) (hρ _)]
  have hD : ∑ q : Fin (discoveryCount k δ) → Pauli n, ∏ j, bellWeight (ρ (Sum.inl j)) (q j) =
      ∏ j, (ρ (Sum.inl j)).trace.re := by
    rw [← Fintype.prod_sum (fun j p => bellWeight (ρ (Sum.inl j)) p)]
    simp only [bell_complete]
  have step : ∀ q : Fin (discoveryCount k δ) → Pauli n,
      ∑ r : Fin (recordCount k δ) → ProductRecord n, ∑ bits : Fin (swapCount δ) → Bool,
        (∏ j, bellWeight (ρ (Sum.inl j)) (q j)) *
        (∏ j, recordWeight (ρ (Sum.inr (Sum.inl j))) (discoveredSupport q) (r j)) *
        ∏ j, swap2 (ρ (Sum.inr (Sum.inr (j, false)))) (ρ (Sum.inr (Sum.inr (j, true)))) (bits j) =
      (∏ j, bellWeight (ρ (Sum.inl j)) (q j)) *
        ((∏ j, (ρ (Sum.inr (Sum.inl j))).trace.re) *
        ∏ j, ((ρ (Sum.inr (Sum.inr (j, false)))).trace.re *
          (ρ (Sum.inr (Sum.inr (j, true)))).trace.re)) := by
    intro q
    simp only [← Finset.mul_sum]
    rw [hS, ← Finset.sum_mul, ← Finset.mul_sum, hR]
    ring
  simp only [step]
  rw [← Finset.sum_mul, hD, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  rw [show ∏ j : Fin (swapCount δ), ((ρ (Sum.inr (Sum.inr (j, false)))).trace.re *
      (ρ (Sum.inr (Sum.inr (j, true)))).trace.re) =
      ∏ j : Fin (swapCount δ), ((ρ (Sum.inr (Sum.inr (j, true)))).trace.re *
      (ρ (Sum.inr (Sum.inr (j, false)))).trace.re) from
      Finset.prod_congr rfl (fun j _ => mul_comm _ _)]
lemma estimatorWeight_smul (k : ℕ) (δ : ℝ) (x : EstimatorSample n k δ)
    (σ : Op (Qubits n × Qubits n)) (c : ℝ) :
    estimatorWeight ((c : ℂ) • σ) k δ x = c ^ (copyCount k δ) * estimatorWeight σ k δ x := by
  have hb : ∀ p, bellWeight ((c : ℂ) • σ) p = c * bellWeight σ p := by
    intro p; simp [bellWeight, Matrix.mul_smul, Matrix.trace_smul, Complex.re_ofReal_mul]
  have hts : traceSystem ((c : ℂ) • σ) = (c : ℂ) • traceSystem σ := by
    ext i j; simp [traceSystem, Finset.mul_sum]
  have hr : ∀ s r, recordWeight ((c : ℂ) • σ) s r = c * recordWeight σ s r := by
    intro s r; unfold recordWeight
    split_ifs
    · rw [hts, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring
    · ring
  have hk : Matrix.kronecker ((c : ℂ) • σ) ((c : ℂ) • σ) = ((c:ℂ) * c) • Matrix.kronecker σ σ := by
    ext i j; simp [Matrix.kronecker, Matrix.kroneckerMap_apply]; ring
  have hsw : ∀ b, swapWeight ((c : ℂ) • σ) b = c^2 * swapWeight σ b := by
    intro b; unfold swapWeight
    rw [hk, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      show ((c:ℂ) * c) = ((c^2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  unfold estimatorWeight discoveryWeight recordsWeight
  simp only [hb, hr, hsw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [copyCount, pow_add, pow_add, pow_mul]
  ring
end LindbladTolerant.Testing.PHI
namespace LindbladTolerant.Testing.PHI
set_option linter.unusedSectionVars false
open LindbladTolerant.Testing Matrix
variable {n : ℕ}
abbrev Slot (n : ℕ) := ℝ × Op (Qubits n × Qubits n)
def est (k : ℕ) (eps1 eps2 : ℝ) {M : ℕ} (f : Fin M → Bool) : ℝ :=
  (successCount f : ℝ) / totalTime k eps1 eps2
def estBranch (k : ℕ) (eps1 eps2 : ℝ) {M : ℕ} (f : Fin M → Bool) : Prop :=
  ¬ (est k eps1 eps2 f ≤ eps2 / (2 * qConstant k)) ∧ ¬ (2*eps2 ≤ est k eps1 eps2 f) ∧
    retainedCount k eps1 eps2 ≤ successCount f
def cconst (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) {M : ℕ} (f : Fin M → Bool) : ℝ :=
  if est k eps1 eps2 f ≤ eps2 / (2 * qConstant k) then (if yes then 1 else 0)
  else if 2*eps2 ≤ est k eps1 eps2 f then (if yes then 0 else 1) else (if yes then 1 else 0)
def evt (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) {M : ℕ} (f : Fin M → Bool) : ℝ → Prop :=
  fun h => (decide (est k eps1 eps2 f * Real.sqrt (1+h) ≤ (eps1+eps2)/2)) = yes
open Classical in
lemma flag_decomp (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) {M : ℕ} (f : Fin M → Bool)
    (σ : Op (Qubits n × Qubits n)) :
    flagDecisionProbability k eps1 eps2 σ f yes =
      if estBranch k eps1 eps2 f then
        estimatorProbability σ k (testAccuracy eps1 eps2) (evt k eps1 eps2 yes f)
      else cconst k eps1 eps2 yes f := by
  unfold flagDecisionProbability estBranch cconst evt est
  dsimp only
  split_ifs <;> first | rfl | (exfalso; tauto)
lemma cconst_bounds (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) {M : ℕ} (f : Fin M → Bool) :
    0 ≤ cconst k eps1 eps2 yes f ∧ cconst k eps1 eps2 yes f ≤ 1 := by
  unfold cconst; split_ifs <;> norm_num
def succSet {M : ℕ} (f : Fin M → Bool) : Finset (Fin M) := Finset.univ.filter (fun j => f j = true)
lemma succSet_card {M : ℕ} (f : Fin M → Bool) : (succSet f).card = successCount f := by
  unfold succSet successCount; congr 1
def embS (k : ℕ) (δ : ℝ) {M : ℕ} (f : Fin M → Bool)
    (h : Fintype.card (Cp k δ) ≤ (succSet f).card) : Cp k δ ↪ (succSet f) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (h.trans (Fintype.card_coe (succSet f)).ge))
def embF (k : ℕ) (δ : ℝ) {M : ℕ} (f : Fin M → Bool)
    (h : Fintype.card (Cp k δ) ≤ (succSet f).card) : Cp k δ ↪ Fin M :=
  (embS k δ f h).trans (Function.Embedding.subtype _)
lemma embF_mem (k : ℕ) (δ : ℝ) {M : ℕ} (f : Fin M → Bool)
    (h : Fintype.card (Cp k δ) ≤ (succSet f).card) (c : Cp k δ) : f (embF k δ f h c) = true := by
  have := (embS k δ f h c).2
  simp only [succSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this
open Classical in
def Gf (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) {M : ℕ} (f : Fin M → Bool) (ω : Fin M → Slot n) : ℝ :=
  if h : estBranch k eps1 eps2 f ∧
      Fintype.card (Cp k (testAccuracy eps1 eps2)) ≤ (succSet f).card then
    ∑ x : EstimatorSample n k (testAccuracy eps1 eps2),
      (if evt k eps1 eps2 yes f (estimatorValue k (testAccuracy eps1 eps2) x) then (1:ℝ) else 0) *
      estML k (testAccuracy eps1 eps2) x
        (fun c => (ω (embF k (testAccuracy eps1 eps2) f h.2 c)).2) *
      ∏ j, (if f j = true ∧ j ∉ Finset.univ.map (embF k (testAccuracy eps1 eps2) f h.2)
        then (ω j).2.trace.re else 1)
  else cconst k eps1 eps2 yes f * ∏ j, (if f j = true then (ω j).2.trace.re else 1)
def Fw (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) (M : ℕ) (ω : Fin M → Slot n) : ℝ :=
  ∑ f : Fin M → Bool, (∏ j, (if f j = true then (1:ℝ) else (ω j).1)) * Gf k eps1 eps2 yes f ω
lemma linR_fst : LinR (fun w : Slot n => w.1) := by
  intro a b x y; simp
lemma linR_tr : LinR (fun w : Slot n => w.2.trace.re) := by
  intro a b x y; simp [Matrix.trace_add, Matrix.trace_smul]
lemma indep_ite_apply {M : ℕ} (P : Prop) [Decidable P] (φ : Slot n → ℝ) (K : ℝ) (j i : Fin M)
    (h : j ≠ i ∨ ¬ P) : Indep i (fun ω : Fin M → Slot n => if P then φ (ω j) else K) := by
  rcases h with h | h
  · exact indep_apply (fun w => if P then φ w else K) h
  · intro ω x; simp [h]
lemma slotLin_ite_apply {M : ℕ} (P : Prop) [Decidable P] (hP : P) (φ : Slot n → ℝ) (hφ : LinR φ)
    (K : ℝ) (i : Fin M) : SlotLin i (fun ω : Fin M → Slot n => if P then φ (ω i) else K) :=
  SlotLin.congr (fun ω => if_pos hP) (slotLin_apply φ hφ i)
lemma slotLin_ite_apply' {M : ℕ} (P : Prop) [Decidable P] (hP : ¬ P) (φ : Slot n → ℝ) (hφ : LinR φ)
    (K : ℝ) (i : Fin M) : SlotLin i (fun ω : Fin M → Slot n => if P then K else φ (ω i)) :=
  SlotLin.congr (fun ω => if_neg hP) (slotLin_apply φ hφ i)
lemma Gf_slotLin (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) {M : ℕ} (f : Fin M → Bool) (i : Fin M)
    (hfi : f i = true) : SlotLin i (Gf (n := n) k eps1 eps2 yes f) := by
  by_cases h : estBranch k eps1 eps2 f ∧
      Fintype.card (Cp k (testAccuracy eps1 eps2)) ≤ (succSet f).card
  · set e := embF k (testAccuracy eps1 eps2) f h.2 with he
    refine SlotLin.congr (fun ω => by rw [Gf, dif_pos h]) (SlotLin.sum _ _ (fun x _ => ?_))
    by_cases hr : ∃ c, e c = i
    · obtain ⟨c0, hc0⟩ := hr
      have hmem : i ∈ Finset.univ.map e := by simp [← hc0]
      refine SlotLin.mul_right (SlotLin.mul_left (indep_const _ _) ?_) ?_
      · have := (estML_slotLin (n := n) k (testAccuracy eps1 eps2) x c0).comp
          (W := Slot n) Prod.snd (fun a b x y => rfl) e e.injective
        rw [hc0] at this
        exact this
      · refine Indep.prod _ _ (fun j _ => indep_ite_apply _ (fun w => w.2.trace.re) 1 j i ?_)
        by_cases hj : j = i
        · right; rw [hj]; tauto
        · left; exact hj
    · push Not at hr
      have hnm : i ∉ Finset.univ.map e := by simpa using hr
      refine SlotLin.mul_left (Indep.mul (indep_const _ _) ?_) ?_
      · exact Indep.comp _ Prod.snd e hr
      · refine SlotLin.prod _ _ i (Finset.mem_univ _)
          (slotLin_ite_apply _ ⟨hfi, hnm⟩ (fun w => w.2.trace.re) linR_tr 1 i) ?_
        intro j _ hj
        exact indep_ite_apply _ (fun w => w.2.trace.re) 1 j i (Or.inl hj)
  · refine SlotLin.congr (fun ω => by rw [Gf, dif_neg h]) (SlotLin.mul_left (indep_const _ _) ?_)
    refine SlotLin.prod _ _ i (Finset.mem_univ _)
      (slotLin_ite_apply _ hfi (fun w => w.2.trace.re) linR_tr 1 i) ?_
    intro j _ hj
    exact indep_ite_apply _ (fun w => w.2.trace.re) 1 j i (Or.inl hj)
lemma Gf_indep (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) {M : ℕ} (f : Fin M → Bool) (i : Fin M)
    (hfi : f i = false) : Indep i (Gf (n := n) k eps1 eps2 yes f) := by
  by_cases h : estBranch k eps1 eps2 f ∧
      Fintype.card (Cp k (testAccuracy eps1 eps2)) ≤ (succSet f).card
  · set e := embF k (testAccuracy eps1 eps2) f h.2 with he
    refine Indep.congr (fun ω => by rw [Gf, dif_pos h]) (Indep.sum _ _ (fun x _ => ?_))
    refine Indep.mul (Indep.mul (indep_const _ _) ?_) ?_
    · refine Indep.comp _ Prod.snd e (fun c hc => ?_)
      have := embF_mem k (testAccuracy eps1 eps2) f h.2 c
      rw [← he, hc, hfi] at this
      exact Bool.false_ne_true this
    · refine Indep.prod _ _ (fun j _ => indep_ite_apply _ (fun w => w.2.trace.re) 1 j i ?_)
      by_cases hj : j = i
      · right; rw [hj, hfi]; simp
      · left; exact hj
  · refine Indep.congr (fun ω => by rw [Gf, dif_neg h]) (Indep.mul (indep_const _ _) ?_)
    refine Indep.prod _ _ (fun j _ => indep_ite_apply _ (fun w => w.2.trace.re) 1 j i ?_)
    by_cases hj : j = i
    · right; rw [hj, hfi]; simp
    · left; exact hj
lemma Fw_slotLin (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) (M : ℕ) (i : Fin M) :
    SlotLin i (Fw (n := n) k eps1 eps2 yes M) := by
  unfold Fw
  refine SlotLin.sum _ _ (fun f _ => ?_)
  by_cases hfi : f i = true
  · refine SlotLin.mul_left ?_ (Gf_slotLin k eps1 eps2 yes f i hfi)
    refine Indep.prod _ _ (fun j _ => ?_)
    by_cases hj : j = i
    · subst hj; intro ω x; simp [hfi]
    · intro ω x
      exact indep_apply (fun w : Slot n => if f j = true then (1:ℝ) else w.1) hj ω x
  · have hfi' : f i = false := by simpa using hfi
    refine SlotLin.mul_right ?_ (Gf_indep k eps1 eps2 yes f i hfi')
    refine SlotLin.prod _ _ i (Finset.mem_univ _)
      (slotLin_ite_apply' _ hfi (fun w => w.1) linR_fst 1 i) ?_
    intro j _ hj
    exact indep_apply (fun w : Slot n => if f j = true then (1:ℝ) else w.1) hj
lemma prod_split {M : ℕ} {C : Type*} [Fintype C] (f : Fin M → Bool) (e : C ↪ Fin M)
    (he : ∀ c, f (e c) = true) (t : Fin M → ℝ) :
    ∏ j, (if f j = true then t j else 1) =
      (∏ c, t (e c)) * ∏ j, (if f j = true ∧ j ∉ Finset.univ.map e then t j else 1) := by
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have hsub : Finset.univ.map e ⊆ Finset.univ.filter (fun j => f j = true) := by
    intro j hj
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hj
    obtain ⟨c, rfl⟩ := hj
    simp [he]
  have hfil : Finset.univ.filter (fun j => f j = true ∧ j ∉ Finset.univ.map e) =
      Finset.univ.filter (fun j => f j = true) \ Finset.univ.map e := by
    ext j; simp [Finset.mem_sdiff]
  rw [hfil, ← Finset.prod_sdiff hsub, Finset.prod_map, mul_comm]
lemma sum_bool_prod {M : ℕ} (a t : Fin M → ℝ) :
    ∑ f : Fin M → Bool, (∏ j, (if f j = true then (1:ℝ) else a j)) *
      ∏ j, (if f j = true then t j else 1) = ∏ j, (a j + t j) := by
  have : ∀ f : Fin M → Bool, (∏ j, (if f j = true then (1:ℝ) else a j)) *
      ∏ j, (if f j = true then t j else 1) =
      ∏ j, (fun j (b : Bool) => if b = true then t j else a j) j (f j) := by
    intro f; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    cases f j <;> simp
  rw [Finset.sum_congr rfl (fun f _ => this f)]
  rw [← Fintype.prod_sum (fun j (b : Bool) => if b = true then t j else a j)]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp [Fintype.sum_bool, add_comm]
lemma trace_re_nonneg_of_psd {I : Type*} [Fintype I] (A : Matrix I I ℂ) (hA : A.PosSemidef) :
    0 ≤ A.trace.re := (Complex.le_def.mp hA.trace_nonneg).1
open Classical in
lemma Gf_bounds (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) {M : ℕ} (f : Fin M → Bool)
    (ω : Fin M → Slot n) (hω : ∀ j, IsStateW (ω j)) :
    0 ≤ Gf k eps1 eps2 yes f ω ∧
      Gf k eps1 eps2 yes f ω ≤ ∏ j, (if f j = true then (ω j).2.trace.re else 1) := by
  have ht : ∀ j, 0 ≤ (ω j).2.trace.re := fun j => trace_re_nonneg_of_psd _ (hω j).2.1
  have hQ : 0 ≤ ∏ j, (if f j = true then (ω j).2.trace.re else 1) :=
    Finset.prod_nonneg (fun j _ => by split_ifs; exacts [ht j, zero_le_one])
  unfold Gf
  split_ifs with h
  · set e := embF k (testAccuracy eps1 eps2) f h.2 with he
    have hPi : 0 ≤ ∏ j, (if f j = true ∧ j ∉ Finset.univ.map e then (ω j).2.trace.re else 1) :=
      Finset.prod_nonneg (fun j _ => by split_ifs; exacts [ht j, zero_le_one])
    have hpsd : ∀ c, ((fun c => (ω (e c)).2) c).PosSemidef := fun c => (hω (e c)).2.1
    constructor
    · refine Finset.sum_nonneg (fun x _ => mul_nonneg (mul_nonneg ?_ ?_) hPi)
      · split_ifs <;> norm_num
      · exact estML_nonneg _ _ x _ hpsd
    · calc _ ≤ ∑ x : EstimatorSample n k (testAccuracy eps1 eps2),
            estML k (testAccuracy eps1 eps2) x (fun c => (ω (e c)).2) *
            ∏ j, (if f j = true ∧ j ∉ Finset.univ.map e then (ω j).2.trace.re else 1) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            have h0 := estML_nonneg _ _ x _ hpsd
            split_ifs
            · simp
            · simp only [zero_mul]; exact mul_nonneg h0 hPi
        _ = (∏ c, (ω (e c)).2.trace.re) *
            ∏ j, (if f j = true ∧ j ∉ Finset.univ.map e then (ω j).2.trace.re else 1) := by
            rw [← Finset.sum_mul, estML_sum _ _ _ (fun c => (hpsd c).1)]
        _ = _ := (prod_split f e (embF_mem _ _ f h.2) (fun j => (ω j).2.trace.re)).symm
  · obtain ⟨c0, c1⟩ := cconst_bounds k eps1 eps2 yes f
    exact ⟨mul_nonneg c0 hQ, by nlinarith⟩
lemma Fw_bounds (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) (M : ℕ) (ω : Fin M → Slot n)
    (hω : ∀ j, IsStateW (ω j)) : 0 ≤ Fw k eps1 eps2 yes M ω ∧ Fw k eps1 eps2 yes M ω ≤ 1 := by
  have ha : ∀ j, 0 ≤ (ω j).1 := fun j => (hω j).1
  have hP : ∀ f : Fin M → Bool, 0 ≤ ∏ j, (if f j = true then (1:ℝ) else (ω j).1) :=
    fun f => Finset.prod_nonneg (fun j _ => by split_ifs; exacts [zero_le_one, ha j])
  unfold Fw
  constructor
  · exact Finset.sum_nonneg (fun f _ => mul_nonneg (hP f) (Gf_bounds k eps1 eps2 yes f ω hω).1)
  · calc _ ≤ ∑ f : Fin M → Bool, (∏ j, (if f j = true then (1:ℝ) else (ω j).1)) *
          ∏ j, (if f j = true then (ω j).2.trace.re else 1) :=
          Finset.sum_le_sum (fun f _ =>
            mul_le_mul_of_nonneg_left (Gf_bounds k eps1 eps2 yes f ω hω).2 (hP f))
      _ = ∏ j, ((ω j).1 + (ω j).2.trace.re) := sum_bool_prod _ _
      _ = 1 := Finset.prod_eq_one (fun j _ => (hω j).2.2)
lemma psd_eq_smul_cond (B : Op (Qubits n × Qubits n)) (hB : B.PosSemidef) :
    B = ((B.trace.re : ℝ) : ℂ) • (if 0 < B.trace.re then ((B.trace.re : ℂ)⁻¹ • B) else 0) := by
  split_ifs with hp
  · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hp.ne'), one_smul]
  · have h0 : B.trace.re = 0 := le_antisymm (not_lt.mp hp) (trace_re_nonneg_of_psd B hB)
    have htr : B.trace = 0 := Complex.ext h0 (herm_trace_im B hB.1)
    rw [smul_zero]
    exact (hB.trace_eq_zero_iff).mp htr
open Classical in
lemma Fw_const (k : ℕ) (eps1 eps2 : ℝ) (yes : Bool) (M : ℕ)
    (hN : copyCount k (testAccuracy eps1 eps2) ≤ retainedCount k eps1 eps2)
    (B : Op (Qubits n × Qubits n)) (hB : B.PosSemidef) :
    Fw k eps1 eps2 yes M (fun _ => ((1 - B.trace.re : ℝ), B)) =
      ∑ f : Fin M → Bool, flagsWeight B.trace.re f *
        flagDecisionProbability k eps1 eps2
          (if 0 < B.trace.re then ((B.trace.re : ℂ)⁻¹ • B) else 0) f yes := by
  set p := B.trace.re with hp
  set σ := (if 0 < B.trace.re then ((B.trace.re : ℂ)⁻¹ • B) else 0) with hσ
  have hBσ : B = (p : ℂ) • σ := psd_eq_smul_cond B hB
  unfold Fw
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [flag_decomp]
  have hfw : (∏ j, (if f j = true then (1:ℝ) else 1 - p)) * ∏ j, (if f j = true then p else 1) =
      flagsWeight p f := by
    unfold flagsWeight; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    cases f j <;> simp
  unfold Gf
  by_cases hb : estBranch k eps1 eps2 f
  · have hc : Fintype.card (Cp k (testAccuracy eps1 eps2)) ≤ (succSet f).card := by
      rw [card_Cp, succSet_card]; exact hN.trans hb.2.2
    rw [dif_pos ⟨hb, hc⟩, if_pos hb]
    set e := embF k (testAccuracy eps1 eps2) f hc with he
    set Pi' := ∏ j, (if f j = true ∧ j ∉ Finset.univ.map e then p else 1) with hPi
    have hsplit := prod_split f e (embF_mem _ _ f hc) (fun _ => p)
    try simp only at hsplit
    rw [Finset.prod_const, Finset.card_univ, card_Cp] at hsplit
    have hterm : ∀ x : EstimatorSample n k (testAccuracy eps1 eps2),
        (if evt k eps1 eps2 yes f (estimatorValue k (testAccuracy eps1 eps2) x) then (1:ℝ) else 0) *
          estML k (testAccuracy eps1 eps2) x (fun _ => B) * Pi' =
        (p ^ copyCount k (testAccuracy eps1 eps2) * Pi') *
          (if evt k eps1 eps2 yes f (estimatorValue k (testAccuracy eps1 eps2) x) then
            estimatorWeight σ k (testAccuracy eps1 eps2) x else 0) := by
      intro x
      rw [estML_const, hBσ, estimatorWeight_smul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
    unfold estimatorProbability
    rw [← hfw, hsplit]
    ring
  · have : ¬ (estBranch k eps1 eps2 f ∧
        Fintype.card (Cp k (testAccuracy eps1 eps2)) ≤ (succSet f).card) := fun h => hb h.1
    rw [dif_neg this, if_neg hb, ← hfw]
    ring
end LindbladTolerant.Testing.PHI
open LindbladTolerant.Testing LindbladTolerant.Testing.PHI in
theorem solution {n : ℕ} (k : ℕ) (eps1 eps2 : ℝ) (M : ℕ)
    (hN : LindbladTolerant.Testing.copyCount k (LindbladTolerant.Testing.testAccuracy eps1 eps2) ≤
      LindbladTolerant.Testing.retainedCount k eps1 eps2)
    (B B' : LindbladTolerant.Testing.Op
      (LindbladTolerant.Testing.Qubits n × LindbladTolerant.Testing.Qubits n))
    (hB : B.PosSemidef) (hB' : B'.PosSemidef) (h1 : B.trace.re ≤ 1) (h1' : B'.trace.re ≤ 1)
    (b : Bool) :
    |(∑ f : Fin M → Bool, LindbladTolerant.Testing.flagsWeight B.trace.re f *
        LindbladTolerant.Testing.flagDecisionProbability k eps1 eps2
          (if 0 < B.trace.re then ((B.trace.re : ℂ)⁻¹ • B) else 0) f b) -
      (∑ f : Fin M → Bool, LindbladTolerant.Testing.flagsWeight B'.trace.re f *
        LindbladTolerant.Testing.flagDecisionProbability k eps1 eps2
          (if 0 < B'.trace.re then ((B'.trace.re : ℂ)⁻¹ • B') else 0) f b)| ≤
      (M : ℝ) * QAlgorithms.traceNorm (B - B') := by
  rw [← Fw_const k eps1 eps2 b M hN B hB, ← Fw_const k eps1 eps2 b M hN B' hB']
  have hu : IsStateW ((1 - B.trace.re : ℝ), B) := ⟨by linarith, hB, by simp⟩
  have hv : IsStateW ((1 - B'.trace.re : ℝ), B') := ⟨by linarith, hB', by simp⟩
  exact hybrid (Fw k eps1 eps2 b M) (Fw_slotLin k eps1 eps2 b M)
    (Fw_bounds k eps1 eps2 b M) _ _ hu hv
