-- Prove2me | Theorems.hex_40.hex_cf.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_liftM_fix
-- name    : Formalism.L2.SG.Pf.Carrier.DFrameAtPf.liftM_fix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:37:24.01462+00:00
-- url     : https://prove2.me/theorems/40cf63d9-6098-542a-b70e-70b696b47a49
-- title:
--   DFrame At Pf: lift M fix
-- statement:
--   The DFrame At Pf construction uses the lift M fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfA.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfA.lean#L117-L121

import Mathlib
import Definitions.hex_42.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfD
import Definitions.hex_15.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfA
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
variable {n k : ℕ} (ε : Fin n → Bool)
variable {ε}

theorem Formalism.L2.SG.Pf.Carrier.DFrameAtPf.liftM_fix {wb : Fin k → Fin n → ℂ} (U : Matrix (Fin k) (Fin k) ℂ) (y : Fin n → ℂ)
    (hy : ∀ i, hJ ε (wb i) y = 0) : liftM ε wb U *ᵥ y = y := by sorry
