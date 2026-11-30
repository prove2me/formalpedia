-- Prove2me | solution 1 for GlobalTheory.PsiBasis.existsUnique_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:48:41.135078+00:00
-- url     : https://prove2.me/submissions/a3859046-e965-4938-8026-43bce99346de

import Mathlib
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Theorems.hex_7a.hex_77.Thm_GlobalTheory_PsiBasis_eq_of_comp_eq
import Theorems.hex_ad.hex_98.Thm_GlobalTheory_PsiBasis_comp_one_add_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PsiBasis
variable {k : Type} [Field k]
variable (l : ℕ) (hl : 0 < l) (φ : k⸨X⸩ →+* k⸨X⸩)
  (hφ : ∀ (x : k⸨X⸩) (m : ℤ), (φ x).coeff m = if (l : ℤ) ∣ m then x.coeff (m / l) else 0)
include hl hφ
namespace GlobalTheory.PsiBasis
theorem _root_.solution (y : k⸨X⸩) :
    ∃! x : Fin l → k⸨X⸩, y = ∑ j : Fin l,
      (1 + (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩)) ^ j.val * φ (x j) := by
  let M : Matrix (Fin l) (Fin l) k⸨X⸩ := fun i j => (j.val.choose i.val : k⸨X⸩)
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular]
    · simp [M]
    · intro i j hij
      have : j.val < i.val := hij
      simp [M, Nat.choose_eq_zero_of_lt this]
  have hb : Function.Bijective M.mulVec :=
    ⟨Matrix.mulVec_injective_iff_isUnit.2 hM, Matrix.mulVec_surjective_iff_isUnit.2 hM⟩
  have key : ∀ (x : Fin l → k⸨X⸩) (i : Fin l), comp l hl i (∑ j : Fin l,
      (1 + (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩)) ^ j.val * φ (x j)) = M.mulVec x i := by
    intro x i
    rw [map_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comp_one_add_pow_mul l hl φ hφ i.2 j.2, nsmul_eq_mul]
  have := hb.existsUnique (fun i : Fin l => comp l hl i y)
  refine (existsUnique_congr fun x => ?_).1 this
  constructor
  · intro h
    refine eq_of_comp_eq l hl φ hφ fun i hi => ?_
    rw [key x ⟨i, hi⟩, h]
  · intro h
    funext i
    rw [← key, ← h]
end GlobalTheory.PsiBasis
