-- Prove2me | Theorems.hex_0b.hex_5c.Thm_Formalism_L2_SG_Pf_AllRowsWt_eJ_selfadj
-- name    : Formalism.L2.SG.Pf.AllRowsWt.eJ_selfadj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:18:38.72164+00:00
-- url     : https://prove2.me/theorems/0b5c3ff8-96b7-5377-b898-7a31b6392d0e
-- title:
--   All Rows Wt: e J selfadj
-- statement:
--   The All Rows Wt construction uses the e J selfadj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L239-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L239-L250

import Mathlib
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsWt
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {g : ℕ} [Fact g.Prime] {N kk s : ℕ}

theorem Formalism.L2.SG.Pf.AllRowsWt.eJ_selfadj (ψ : AddChar (ZMod g) ℂ) : conjA (eJ g N kk s ψ) = eJ g N kk s ψ := by sorry
