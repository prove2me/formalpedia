-- Prove2me | Theorems.hex_45.hex_74.Thm_Formalism_L2_SG_Pf_BH_VL_cw_bound
-- name    : Formalism.L2.SG.Pf.BH.VL.cw_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:19.770765+00:00
-- url     : https://prove2.me/theorems/45741632-f4a4-5b1f-a19b-3c95747404d9
-- title:
--   VL: cw bound
-- statement:
--   The VL construction uses the cw bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L130-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L130-L142

import Mathlib
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_17.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.VL
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.BH.VL.cw_bound {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ c : Fin r → ℂ, 2 * ∑ a, ‖c a - 1‖ ^ 2 < δ ^ 2 →
    |Formalism.FourierDecayAlt.B2.cWeight k r c - 1| < ε := by sorry
