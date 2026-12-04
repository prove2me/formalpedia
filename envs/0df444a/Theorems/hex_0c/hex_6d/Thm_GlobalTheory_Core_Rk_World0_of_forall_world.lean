-- Prove2me | Theorems.hex_0c.hex_6d.Thm_GlobalTheory_Core_Rk_World0_of_forall_world
-- name    : GlobalTheory.Core.Rk.World0.of_forall_world
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:35:11.845843+00:00
-- url     : https://prove2.me/theorems/0c6dc880-c7f3-5c79-ba78-a9ad8e1f73f2
-- title:
--   World0: of forall world
-- statement:
--   The World0 construction uses the of forall world property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/MiPinned0OfGap.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/MiPinned0OfGap.lean#L54-L55

import Mathlib
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_39.hex_29.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_AutomorphicFormsFiniteDimensional
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WuDecayOfGap
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_b8.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinned0OfGap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7f.hex_b4.Thm_GlobalTheory_Core_Rk_TrueD_bare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.SG.PackageTie2 Formalism.L2.SG.SpectralTiesReal Formalism.L2.SG.ConcreteSettingExists
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open GlobalTheory.Mem GlobalTheory.Mem.Col2
variable {B : Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)}

theorem GlobalTheory.Core.Rk.World0.of_forall_world {Q : World0 I l Z → Prop} (hQ : ∀ w : World I l Z, Q w.bare) (h : GapHyp (I.rec7 l Z))
    (w : World0 I l Z) : Q w := by sorry
