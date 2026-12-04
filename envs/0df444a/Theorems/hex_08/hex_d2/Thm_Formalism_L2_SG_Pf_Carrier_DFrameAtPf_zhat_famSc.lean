-- Prove2me | Theorems.hex_08.hex_d2.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_zhat_famSc
-- name    : Formalism.L2.SG.Pf.Carrier.DFrameAtPf.zhat_famSc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:44:33.963319+00:00
-- url     : https://prove2.me/theorems/08d2f2b0-af20-5362-bfb7-88acce70bfb2
-- title:
--   DFrame At Pf: zhat fam Sc
-- statement:
--   The DFrame At Pf construction uses the zhat fam Sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfB.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfB.lean#L27-L33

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

theorem Formalism.L2.SG.Pf.Carrier.DFrameAtPf.zhat_famSc (sc : ℝ) (e : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ) (G : Matrix (Fin n) (Fin n) ℂ) :
    Zhat ε (famSc sc e z) (famSc sc e z') G =
      diagonal (lamS r sc) * Zhat ε (fam e z) (fam e z') G * diagonal (lamS r sc) := by sorry
