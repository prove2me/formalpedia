-- Prove2me | solution 1 for DepthOneCSS.carbon_layer
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:15:48.703522+00:00
-- url     : https://prove2.me/submissions/3a3fbcd3-d699-4141-bb26-3c7127a7987f

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_b4.hex_b5.Def_DepthOneCSS_Carbon

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

namespace P2M_c7d50504

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

/-! ## Part 1: the layer is diagonal -/

lemma tri_phase (a b c : ZMod 2) :
    I ^ a.val * (-I) ^ (a.val * b.val) * (-I) ^ (a.val * c.val) * I ^ (b.val * c.val) =
      I ^ ((a.val : ℤ) - a.val * b.val - a.val * c.val + b.val * c.val) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> norm_num [ZMod.val_one]

lemma layer_diag : carbonLayer = Matrix.diagonal (fun x => I ^ triangleExponent x) := by
  simp only [carbonLayer, triangleGate, sGateOn, csDagGateOn, csGateOn,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rw [tri_phase, tri_phase, tri_phase, tri_phase, ← zpow_add₀ I_ne_zero, ← zpow_add₀ I_ne_zero,
    ← zpow_add₀ I_ne_zero]
  congr 1
  simp only [triangleExponent, Fin.sum_univ_four]
  rfl

/-! ## Part 2: the integer identity -/

lemma ident : ∀ xa xb xc : ZMod 2,
    ((xa + xc).val : ℤ) - (xa + xc).val * (xb + xc).val =
      (xa.val : ℤ) - xa.val * xb.val - xa.val * xc.val + xb.val * xc.val := by
  decide

/-! ## Part 3: parities -/

def par (x : BVec (Fin 12)) : BVec (Fin 8) :=
  fun i => x ⟨i.val, by omega⟩ + x ⟨11 - i.val / 2, by omega⟩

lemma par_eq (x : BVec (Fin 12)) :
    parities carbonM (fun j => x (finSumFinEquiv j)) = par x := by
  funext i
  fin_cases i <;>
    simp [parities, seedPart, kernelPart, mulVec, dotProduct, Fin.sum_univ_four, carbonM, par] <;>
    rfl

lemma T_par (x : BVec (Fin 12)) : triangleExponent x = pairExponent (par x) := by
  unfold triangleExponent pairExponent
  apply Finset.sum_congr rfl
  intro p _
  fin_cases p <;> exact (ident _ _ _).symm

lemma T_eq_P (x : BVec (Fin 12)) :
    triangleExponent x = pairExponent (parities carbonM fun j => x (finSumFinEquiv j)) := by
  rw [par_eq, T_par]

def parLin : BVec (Fin 12) →ₗ[ZMod 2] BVec (Fin 8) where
  toFun := par
  map_add' x y := by funext i; simp only [par, Pi.add_apply]; ring
  map_smul' c x := by funext i; simp only [par, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma parLin_apply (x : BVec (Fin 12)) : parLin x = par x := rfl

lemma par_add (x y : BVec (Fin 12)) : par (x + y) = par x + par y := parLin.map_add x y

lemma par_toCarbon (v : BVec (Fin 8)) : par (toCarbon v) = v := by
  funext i
  simp only [par, toCarbon]
  have h1 : i.val < 8 := i.isLt
  have h2 : ¬ (11 - i.val / 2 < 8) := by omega
  simp [h1, h2]

/-! ## Spans -/

lemma mem_perp {ι : Type*} [Fintype ι] (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma mem_perp_span {ι : Type*} [Fintype ι] (S : Set (BVec ι)) (v : BVec ι) :
    v ∈ perp (Submodule.span (ZMod 2) S) ↔ ∀ s ∈ S, s ⬝ᵥ v = 0 := by
  rw [mem_perp]
  constructor
  · intro h s hs; exact h s (Submodule.subset_span hs)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

lemma frozen_SX_eq : frozenCube.SX =
    Submodule.span (ZMod 2) {(lab [1, 3, 5, 7] : BVec (Fin 8)), lab [2, 4, 6, 8]} := by
  show Submodule.span (ZMod 2) _ = _
  congr 1
  ext v
  simp

lemma par_x1 : par (lab [1, 3, 5, 7]) = (lab [1, 3, 5, 7] : BVec (Fin 8)) := by
  unfold par lab; decide +kernel
lemma par_x2 : par (lab [2, 4, 6, 8]) = (lab [2, 4, 6, 8] : BVec (Fin 8)) := by
  unfold par lab; decide +kernel
lemma par_x3 : par (lab [1, 2, 7, 8, 9, 12]) = 0 := by
  unfold par lab; decide +kernel
lemma par_x4 : par (lab [1, 2, 5, 6, 10, 12]) = 0 := by
  unfold par lab; decide +kernel
lemma par_x5 : par (lab [1, 2, 3, 4, 11, 12]) = 0 := by
  unfold par lab; decide +kernel

lemma carbon_SX_le : carbon.SX ≤ frozenCube.SX.comap parLin := by
  show Submodule.span (ZMod 2) _ ≤ _
  rw [Submodule.span_le]
  intro v hv
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hv
  have hgen : ∀ w ∈ ({(lab [1, 3, 5, 7] : BVec (Fin 8)), lab [2, 4, 6, 8]} : Set _),
      w ∈ frozenCube.SX := by
    intro w hw
    rw [frozen_SX_eq]; exact Submodule.subset_span hw
  rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    rw [SetLike.mem_coe, Submodule.mem_comap, parLin_apply]
  · rw [par_x1]; exact hgen _ (by simp)
  · rw [par_x2]; exact hgen _ (by simp)
  · rw [par_x3]; exact Submodule.zero_mem _
  · rw [par_x4]; exact Submodule.zero_mem _
  · rw [par_x5]; exact Submodule.zero_mem _

lemma par_SX {g : BVec (Fin 12)} (hg : g ∈ carbon.SX) :
    ∃ c d : ZMod 2, c • (lab [1, 3, 5, 7] : BVec (Fin 8)) + d • lab [2, 4, 6, 8] = par g := by
  have := carbon_SX_le hg
  rw [Submodule.mem_comap, frozen_SX_eq, Submodule.mem_span_pair] at this
  exact this

lemma dot_par (z : BVec (Fin 8)) (c : BVec (Fin 12))
    (h : ∀ k : Fin 12, z ⬝ᵥ par (Pi.single k 1) = c k) (x : BVec (Fin 12)) :
    z ⬝ᵥ par x = c ⬝ᵥ x := by
  have hx : x = ∑ k, x k • (Pi.single k 1 : BVec (Fin 12)) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  have hp : par x = ∑ k, x k • par (Pi.single k 1) := by
    conv_lhs => rw [hx]
    rw [← parLin_apply, map_sum]
    simp only [map_smul, parLin_apply]
  rw [hp, dotProduct_sum]
  simp only [dotProduct_smul, h, smul_eq_mul]
  simp only [dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma dz1 : ∀ k : Fin 12, (lab [1, 6, 7, 8] : BVec (Fin 8)) ⬝ᵥ par (Pi.single k 1) =
    (lab [1, 6, 7, 8, 10, 12] : BVec (Fin 12)) k := by
  unfold par lab; decide +kernel
lemma dz2 : ∀ k : Fin 12, (lab [2, 5, 6, 7] : BVec (Fin 8)) ⬝ᵥ par (Pi.single k 1) =
    (lab [2, 5, 6, 7, 9, 12] : BVec (Fin 12)) k := by
  unfold par lab; decide +kernel
lemma dz3 : ∀ k : Fin 12, (lab [3, 5, 6, 8] : BVec (Fin 8)) ⬝ᵥ par (Pi.single k 1) =
    (lab [3, 5, 6, 8, 9, 11] : BVec (Fin 12)) k := by
  unfold par lab; decide +kernel
lemma dz4 : ∀ k : Fin 12, (lab [4, 5, 7, 8] : BVec (Fin 8)) ⬝ᵥ par (Pi.single k 1) =
    (lab [4, 5, 7, 8, 10, 11] : BVec (Fin 12)) k := by
  unfold par lab; decide +kernel

/-! ## Finite phase checks on the frozen cube -/

lemma F1 : ∀ s : BVec (Fin 8), (lab [1, 6, 7, 8] : BVec (Fin 8)) ⬝ᵥ s = 0 →
    (lab [2, 5, 6, 7] : BVec (Fin 8)) ⬝ᵥ s = 0 →
    (lab [3, 5, 6, 8] : BVec (Fin 8)) ⬝ᵥ s = 0 → (lab [4, 5, 7, 8] : BVec (Fin 8)) ⬝ᵥ s = 0 →
    ∀ c d : ZMod 2,
      pairExponent (s + (c • lab [1, 3, 5, 7] + d • lab [2, 4, 6, 8])) % 4 =
        pairExponent s % 4 := by
  unfold pairExponent lab
  decide +kernel

lemma F2 : ∀ l0 l1 c d : ZMod 2,
    pairExponent (l0 • lab [1, 2, 5, 8] + l1 • lab [1, 3, 4, 8] +
      (c • lab [1, 3, 5, 7] + d • lab [2, 4, 6, 8])) % 4 =
        ((l0.val : ℤ) + l1.val - l0.val * l1.val) % 4 := by
  unfold pairExponent lab
  decide +kernel

lemma I_zpow_mod (m n : ℤ) (h : m % 4 = n % 4) : I ^ m = I ^ n := by
  have hI4 : I ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four]
  rw [← Int.mul_ediv_add_emod m 4, ← Int.mul_ediv_add_emod n 4, h, zpow_add₀ I_ne_zero,
    zpow_add₀ I_ne_zero, _root_.zpow_mul, _root_.zpow_mul, hI4, _root_.one_zpow, _root_.one_zpow]

/-! ## Code space generalities -/

section General

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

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

/-! ## Part 4 -/

lemma carbon_perp_par {x : BVec (Fin 12)} (hx : x ∈ perp carbon.SZ) :
    (lab [1, 6, 7, 8] : BVec (Fin 8)) ⬝ᵥ par x = 0 ∧
    (lab [2, 5, 6, 7] : BVec (Fin 8)) ⬝ᵥ par x = 0 ∧
    (lab [3, 5, 6, 8] : BVec (Fin 8)) ⬝ᵥ par x = 0 ∧
    (lab [4, 5, 7, 8] : BVec (Fin 8)) ⬝ᵥ par x = 0 := by
  have hx' : x ∈ perp (Submodule.span (ZMod 2) _) := hx
  rw [mem_perp_span] at hx'
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hx'
  obtain ⟨h1, h2, h3, h4, -⟩ := hx'
  rw [dot_par _ _ dz1, dot_par _ _ dz2, dot_par _ _ dz3, dot_par _ _ dz4]
  exact ⟨h1, h2, h3, h4⟩

lemma preserves : PreservesCode carbon carbonLayer := by
  rw [layer_diag]
  apply diag_preserves
  intro x hx g hg
  obtain ⟨c, d, hcd⟩ := par_SX hg
  obtain ⟨h1, h2, h3, h4⟩ := carbon_perp_par hx
  apply I_zpow_mod
  rw [T_par, T_par, par_add, ← hcd]
  exact F1 _ h1 h2 h3 h4 c d

/-! ## Part 5 -/

lemma action (lam : BVec (Fin 2)) :
    carbonLayer *ᵥ logicalState carbon (fun j => toCarbon (frozenXbar j)) lam =
      (I ^ (((lam 0).val : ℤ) + (lam 1).val - (lam 0).val * (lam 1).val)) •
        logicalState carbon (fun j => toCarbon (frozenXbar j)) lam := by
  rw [layer_diag]
  funext x
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  unfold logicalState
  split_ifs with h
  · rw [mul_one, mul_one]
    apply I_zpow_mod
    obtain ⟨c, d, hcd⟩ := par_SX h
    have hx : x = ∑ j, lam j • toCarbon (frozenXbar j) +
        (x - ∑ j, lam j • toCarbon (frozenXbar j)) := by abel
    rw [T_par, hx, par_add, ← hcd, Fin.sum_univ_two, par_add, ← parLin_apply, ← parLin_apply,
      map_smul, map_smul, parLin_apply, parLin_apply, par_toCarbon, par_toCarbon]
    exact F2 _ _ c d
  · rw [mul_zero, mul_zero]

end P2M_c7d50504

open P2M_c7d50504 in
theorem solution :
    carbonLayer = Matrix.diagonal (fun x => I ^ triangleExponent x) ∧
    (∀ xa xb xc : ZMod 2,
      ((xa + xc).val : ℤ) - (xa + xc).val * (xb + xc).val =
        (xa.val : ℤ) - xa.val * xb.val - xa.val * xc.val + xb.val * xc.val) ∧
    (∀ x : BVec (Fin 12),
      triangleExponent x = pairExponent (parities carbonM fun j => x (finSumFinEquiv j))) ∧
    PreservesCode carbon carbonLayer ∧
    ∀ lam : BVec (Fin 2),
      carbonLayer *ᵥ logicalState carbon (fun j => toCarbon (frozenXbar j)) lam =
        (I ^ (((lam 0).val : ℤ) + (lam 1).val - (lam 0).val * (lam 1).val)) •
          logicalState carbon (fun j => toCarbon (frozenXbar j)) lam :=
  ⟨layer_diag, ident, T_eq_P, preserves, action⟩
