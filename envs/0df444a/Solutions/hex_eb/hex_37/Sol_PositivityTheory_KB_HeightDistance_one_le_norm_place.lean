-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.one_le_norm_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:05:52.582314+00:00
-- url     : https://prove2.me/submissions/593802ca-c541-47ea-810a-6f2ad60f9c69

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT Filter Topology
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution [IsTotallyComplex L] (x : 𝓞 L) (hx : x ≠ 0) :
    ∃ w : InfinitePlace L, 1 ≤ ‖embO w x‖ ^ 2 := by
  classical
  by_contra hne
  push_neg at hne
  have heq : ∀ w : InfinitePlace L, ‖embO w x‖ = w (x : L) := by
    intro w
    simp [embO, NumberField.InfinitePlace.norm_embedding_eq]
  have hnn : ∀ w : InfinitePlace L, 0 ≤ w (x : L) := fun w => heq w ▸ norm_nonneg _
  have hlt : ∀ w : InfinitePlace L, w (x : L) < 1 := by
    intro w
    have h1 := hne w
    rw [heq] at h1
    nlinarith [hnn w]
  have hnorm : (1 : ℝ) ≤ ((|Algebra.norm ℚ (x : L)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    have : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
    exact_mod_cast Int.one_le_abs this
  rw [← NumberField.InfinitePlace.prod_eq_abs_norm] at hnorm
  obtain ⟨w0⟩ := (inferInstance : Nonempty (InfinitePlace L))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w0)] at hnorm
  have h1 : w0 (x : L) ^ w0.mult < 1 := pow_lt_one₀ (hnn w0) (hlt w0) (by have := w0.mult_pos; omega)
  have h2 : ∏ w ∈ Finset.univ.erase w0, w (x : L) ^ w.mult ≤ 1 :=
    Finset.prod_le_one (fun w _ => pow_nonneg (hnn w) _) (fun w _ => pow_le_one₀ (hnn w) (hlt w).le)
  have h3 : 0 ≤ w0 (x : L) ^ w0.mult := pow_nonneg (hnn w0) _
  nlinarith
end PositivityTheory.KB.HeightDistance
