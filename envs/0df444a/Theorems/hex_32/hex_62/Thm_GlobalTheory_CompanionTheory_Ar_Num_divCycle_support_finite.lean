-- Prove2me | Theorems.hex_32.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Num_divCycle_support_finite
-- name    : GlobalTheory.CompanionTheory.Ar.Num.divCycle_support_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:03:19.577299+00:00
-- url     : https://prove2.me/theorems/326250c3-e74c-5f37-8288-16f17d696800
-- title:
--   Num: div Cycle support finite
-- statement:
--   The Num construction uses the div Cycle support finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/DivisorCycleSubstitution.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/DivisorCycleSubstitution.lean#L12-L24

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_ff.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleListPermInvariantStatement
import Definitions.hex_e1.hex_49.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivisorCycleListAdditiveStatement
import Definitions.hex_f1.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HomogeneousClassSubstitutionStatement
import Definitions.hex_d2.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivisorCycleSubstitution
import Theorems.hex_96.hex_54.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_divCycle_support_finite_8449e904c3ec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.divCycle_support_finite {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (P : Ideal (MRing ι O)) (f : MRing ι O) : (Function.support (divCycle P f)).Finite := by sorry
