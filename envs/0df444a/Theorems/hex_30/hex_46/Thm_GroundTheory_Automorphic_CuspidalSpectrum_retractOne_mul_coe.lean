-- Prove2me | Theorems.hex_30.hex_46.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_mul_coe
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.retractOne_mul_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:22:25.932477+00:00
-- url     : https://prove2.me/theorems/30468969-329f-59ed-b3b0-384ee27d6030
-- title:
--   Cuspidal Spectrum: retract One mul coe
-- statement:
--   The Cuspidal Spectrum construction uses the retract One mul coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L36-L38

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n

theorem GroundTheory.Automorphic.CuspidalSpectrum.retractOne_mul_coe (g : AdelicGLn.AdelicGL K n) (x : normOneGL K n) :
    retractOne (g * (x : AdelicGLn.AdelicGL K n)) = retractOne g * x := by sorry
