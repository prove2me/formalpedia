-- Prove2me | solution 1 for GlobalTheory.T.frobenius_ratio_pi_congr_tame_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:54:34.411083+00:00
-- url     : https://prove2.me/submissions/f860df77-9f92-4a1a-b841-6af29b17fbe5

import Mathlib
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRatioPiCongrTameUnit
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_82.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRatioPiCongrTameUnitStatement
import Theorems.hex_f7.hex_1a.Thm_GlobalTheory_TameRatio_ratio_cong


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] (v : HeightOneSpectrum (𝓞 E))
    (A : ValuationSubring Ω), IsPlaceOver A v → ∀ u : 𝓞 E, u ∉ v.asIdeal → ∀ π t : Ω, π ≠ 0 →
    t ^ (normV v - 1) = algebraMap E Ω (u : E) → ∀ τ τ' : G E Ω, IsFrob (F := E) A (normV v) τ →
    IsFrob (F := E) A (normV v) τ' → τ π = π → τ' (π * t) = π * t →
    A.valuation ((τ'⁻¹ * τ) π / π - algebraMap E Ω (u : E)) < 1 := by
  first | exact @GlobalTheory.TameRatio.ratio_cong | exact GlobalTheory.TameRatio.ratio_cong | (intros; apply GlobalTheory.TameRatio.ratio_cong <;> assumption)
end _root_.GlobalTheory.T
