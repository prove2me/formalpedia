-- Prove2me | Theorems.hex_38.hex_cd.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_famSc_eq
-- name    : Formalism.L2.SG.Pf.Carrier.DFrameAtPf.famSc_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:09:11.325234+00:00
-- url     : https://prove2.me/theorems/38cd53e2-9d80-57b9-adc4-8bcf83db3627
-- title:
--   DFrame At Pf: fam Sc eq
-- statement:
--   The DFrame At Pf construction uses the fam Sc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfB.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfB.lean#L24-L25

import Mathlib
import Definitions.hex_15.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfA
import Definitions.hex_38.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.DFrameAtPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.PtRepPf
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}

theorem Formalism.L2.SG.Pf.Carrier.DFrameAtPf.famSc_eq (sc : ℝ) (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) :
    famSc sc e z = fun a => lamS r sc a • fam e z a := by sorry
