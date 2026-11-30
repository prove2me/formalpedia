-- Prove2me | solution 1 for PI.NormGramAtOrigin.UnitaryGroupMassFormula.exists_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:54.853037+00:00
-- url     : https://prove2.me/submissions/aca5505e-84d3-4a5c-b36f-87740765d2b4

import Mathlib
import Definitions.hex_7a.hex_45.Def_Formalism_PeriodIntegrals_NormGramAtOrigin
import Definitions.hex_13.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrthogonalFamilyExistence_ExistsOrthFamily
import Theorems.hex_61.hex_61.Thm_PI_NormGramAtOrigin_UnitaryGroupMassFormula_hform_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.NormGramAtOrigin PI.NormGramAtOrigin.UnitaryGroupMassFormula
open Matrix
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
namespace PI.NormGramAtOrigin.UnitaryGroupMassFormula
theorem _root_.solution (J : Matrix (Fin n) (Fin n) E) (hdet : J.det ≠ 0) (y : Fin n → E)
    (hy : y ≠ 0) : ∃ z, hform (starRingEnd E) J y z ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hdet
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨fun i => starRingEnd E (y i), ?_, ?_⟩
  · intro h
    apply hy
    ext i
    have h1 := congrFun h i
    simpa using h1
  · ext j
    have h1 := hcon (Pi.single j 1)
    rw [hform_eq] at h1
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using h1
end PI.NormGramAtOrigin.UnitaryGroupMassFormula
