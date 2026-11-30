-- Prove2me | Theorems.hex_46.hex_39.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_apply_der
-- name    : Formalism.L2.SG.Pf.admitted.SkewDerivative.apply_der
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:40:03.282236+00:00
-- url     : https://prove2.me/theorems/4639c9de-7c10-58db-b62e-d5395c891594
-- title:
--   Skew Derivative: apply der
-- statement:
--   The Skew Derivative construction uses the apply der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/OneParamHasDerivAt.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/OneParamHasDerivAt.lean#L56-L58

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_60.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_OneParamHasDerivAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted Formalism.L2.SG.Pf.admitted.SkewDerivative
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

theorem Formalism.L2.SG.Pf.admitted.SkewDerivative.apply_der {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {φ : ℝ → F →L[ℂ] G} {A : F →L[ℂ] G} (hA : HasDerivAt φ A 0) (x : F) :
    HasDerivAt (fun t => φ t x) (A x) 0 := by sorry
