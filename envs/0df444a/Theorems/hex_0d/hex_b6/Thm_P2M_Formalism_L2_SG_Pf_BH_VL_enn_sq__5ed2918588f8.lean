-- Prove2me | Theorems.hex_0d.hex_b6.Thm_P2M_Formalism_L2_SG_Pf_BH_VL_enn_sq__5ed2918588f8
-- name    : P2M_Formalism_L2_SG_Pf_BH_VL_enn_sq__5ed2918588f8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:33:53.044101+00:00
-- url     : https://prove2.me/theorems/0db6be57-c851-5eb7-b28c-2cb4d1247f48
-- title:
--   P2 M Formalism L2 SG Pf BH VL enn sq  5ed2918588f8: P2 M Formalism L2 SG Pf BH VL enn sq  5ed2918588f8
-- statement:
--   The P2 M Formalism L2 SG Pf BH VL enn sq  5ed2918588f8 construction uses the P2 M Formalism L2 SG Pf BH VL enn sq  5ed2918588f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L190-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHVolLim.lean#L190-L191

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

theorem P2M_Formalism_L2_SG_Pf_BH_VL_enn_sq__5ed2918588f8 {E : Type*} [NormedAddCommGroup E] (y : E) : ((‖y‖₊ : ℝ≥0∞)) ^ 2 = ENNReal.ofReal (‖y‖ ^ 2) := by sorry

alias «Formalism».«L2».«SG».«Pf».«BH».«VL».«enn_sq'» := P2M_Formalism_L2_SG_Pf_BH_VL_enn_sq__5ed2918588f8
