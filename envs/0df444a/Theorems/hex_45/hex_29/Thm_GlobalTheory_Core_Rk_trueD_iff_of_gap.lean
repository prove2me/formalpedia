-- Prove2me | Theorems.hex_45.hex_29.Thm_GlobalTheory_Core_Rk_trueD_iff_of_gap
-- name    : GlobalTheory.Core.Rk.trueD_iff_of_gap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:33:27.814987+00:00
-- url     : https://prove2.me/theorems/4529815a-1cce-5547-a4d4-07a31082db90
-- title:
--   Rk: true D iff of gap
-- statement:
--   The Rk construction uses the true D iff of gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/MiPinned0OfGap.lean#L62-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/MiPinned0OfGap.lean#L62-L62

import Mathlib
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_39.hex_29.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_AutomorphicFormsFiniteDimensional
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WuDecayOfGap
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_b8.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinned0OfGap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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

theorem GlobalTheory.Core.Rk.trueD_iff_of_gap {D : D7} (h : GapHyp D) : TrueD D ↔ IsTrueColumnDatum D := by sorry
