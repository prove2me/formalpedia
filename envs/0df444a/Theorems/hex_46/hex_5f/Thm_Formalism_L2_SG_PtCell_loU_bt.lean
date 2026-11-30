-- Prove2me | Theorems.hex_46.hex_5f.Thm_Formalism_L2_SG_PtCell_loU_bt
-- name    : Formalism.L2.SG.PtCell.loU_bt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:51:11.187811+00:00
-- url     : https://prove2.me/theorems/465f69fa-80e3-4189-ad23-c0c32b617d96
-- title:
--   Pt Cell: lo U bt
-- statement:
--   The Pt Cell construction uses the lo U bt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PtCellUniq.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PtCellUniq.lean#L16-L17

import Mathlib
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f4.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpUMul
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PtCell
open Matrix
variable {K : Type*} [Field K] {N : ℕ}

theorem Formalism.L2.SG.PtCell.loU_bt {L : Matrix (Fin N) (Fin N) K} (h : LoU L) : L.BlockTriangular OrderDual.toDual := by sorry
