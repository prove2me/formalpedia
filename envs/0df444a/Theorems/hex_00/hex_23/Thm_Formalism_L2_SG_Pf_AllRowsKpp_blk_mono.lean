-- Prove2me | Theorems.hex_00.hex_23.Thm_Formalism_L2_SG_Pf_AllRowsKpp_blk_mono
-- name    : Formalism.L2.SG.Pf.AllRowsKpp.blk_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:13:08.056901+00:00
-- url     : https://prove2.me/theorems/0023f102-67dc-5128-8068-8d4b22da6ee1
-- title:
--   All Rows Kpp: blk mono
-- statement:
--   The All Rows Kpp construction uses the blk mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsKpp.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsKpp.lean#L34-L36

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Theorems.hex_27.hex_14.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}

theorem Formalism.L2.SG.Pf.AllRowsKpp.blk_mono (rS k : ℕ) {i j : ℕ} (h : i ≤ j) : Formalism.MainNotions.StandardLattice.blk rS k i ≤ Formalism.MainNotions.StandardLattice.blk rS k j := by sorry
