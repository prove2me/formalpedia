-- Prove2me | solution 1 for GlobalTheory.T.representation_inputs_all_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:06:56.947767+00:00
-- url     : https://prove2.me/submissions/48971942-85d0-4838-8666-dc402d4ca1ec

import Mathlib
import Definitions.hex_74.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationInputsAllParts
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_b0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationInputsAllPartsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_a6.hex_e8.Thm_GlobalTheory_Fc_Ind_atAll_fourRows


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.CasselmanWallach → ∀ (𝒜 : FamClass) (σ : RawSel Part 𝒜), AtAll PFire 𝒜 σ ∧ AtAll PRB 𝒜 σ ∧ AtAll PThR 𝒜 σ ∧ AtAll PFrames 𝒜 σ := by
  first | exact @GlobalTheory.Fc.Ind.atAll_fourRows | exact GlobalTheory.Fc.Ind.atAll_fourRows | (intros; apply GlobalTheory.Fc.Ind.atAll_fourRows <;> assumption)
end _root_.GlobalTheory.T
