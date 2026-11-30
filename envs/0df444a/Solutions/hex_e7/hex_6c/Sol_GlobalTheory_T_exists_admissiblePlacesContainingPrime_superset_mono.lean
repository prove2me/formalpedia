-- Prove2me | solution 1 for GlobalTheory.T.exists_admissiblePlacesContainingPrime_superset_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:06:36.084833+00:00
-- url     : https://prove2.me/submissions/92334f4b-03bf-4d7e-9fc7-34bca1a31fae

import Mathlib
import Definitions.hex_12.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissiblePlacesContainingPrimeSupersetMon
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_22.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissiblePlacesContainingPrimeSupersetMonStatement
import Theorems.hex_32.hex_9c.Thm_GlobalTheory_CNorm_exists_admissiblePlaces_superset_and_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F], 0 < p → (∀ S₀ : Finset (HeightOneSpectrum (𝓞 F)), ∃ S, S₀ ⊆ S ∧ AdmP p F S) ∧ ∀ S T : Finset (HeightOneSpectrum (𝓞 F)), S ⊆ T → AdmP p F S → AdmP p F T := by
  first | exact @GlobalTheory.CNorm.exists_admissiblePlaces_superset_and_mono | exact GlobalTheory.CNorm.exists_admissiblePlaces_superset_and_mono | (intros; apply GlobalTheory.CNorm.exists_admissiblePlaces_superset_and_mono <;> assumption)
end _root_.GlobalTheory.T
