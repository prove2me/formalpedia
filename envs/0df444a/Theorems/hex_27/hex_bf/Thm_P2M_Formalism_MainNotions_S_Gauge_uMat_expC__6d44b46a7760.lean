-- Prove2me | Theorems.hex_27.hex_bf.Thm_P2M_Formalism_MainNotions_S_Gauge_uMat_expC__6d44b46a7760
-- name    : P2M_Formalism_MainNotions_S_Gauge_uMat_expC__6d44b46a7760
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:07:46.324503+00:00
-- url     : https://prove2.me/theorems/27bf630f-37de-4dd5-a109-e4d6aa767e04
-- title:
--   P2 M Formalism Main Notions S Gauge u Mat exp C  6d44b46a7760: P2 M Formalism Main Notions S Gauge u Mat exp C  6d44b46a7760
-- statement:
--   The P2 M Formalism Main Notions S Gauge u Mat exp C  6d44b46a7760 construction uses the P2 M Formalism Main Notions S Gauge u Mat exp C  6d44b46a7760 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L167-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L167-L168

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
open scoped Matrix.Norms.Operator

theorem P2M_Formalism_MainNotions_S_Gauge_uMat_expC__6d44b46a7760 (ε : Fin n → Bool) (t : EL ε) : uMat (expC ε t) = NormedSpace.exp (linT ε t) := by sorry

alias «Formalism».«MainNotions».«S».«Gauge».«uMat_expC'» := P2M_Formalism_MainNotions_S_Gauge_uMat_expC__6d44b46a7760
