-- Prove2me | Theorems.hex_2c.hex_03.Thm_Formalism_L2_SG_Pf_AllRowsPCount_sumW_single
-- name    : Formalism.L2.SG.Pf.AllRowsPCount.sumW_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:54:36.557753+00:00
-- url     : https://prove2.me/theorems/2c037f15-c16a-5be0-a149-3739f57dfb2b
-- title:
--   All Rows PCount: sum W single
-- statement:
--   The All Rows PCount construction uses the sum W single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L209-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L209-L227

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
variable {D : D7}

theorem Formalism.L2.SG.Pf.AllRowsPCount.sumW_single (k : Fin 2) (f : Polynomial (ZMod (D.host.g k))) (g : GL (Fin D.R.r) (ZMod (D.host.g k))) :
    ∑ c : Fin D.R.r → ZMod (D.host.g k),
      (if Formalism.CyclotomicNorms.monicOf c = f then (D.ntypes.eSer k (Formalism.CyclotomicNorms.monicOf c)).coeff g else 0) =
      (D.ntypes.eSer k f).coeff g := by sorry
