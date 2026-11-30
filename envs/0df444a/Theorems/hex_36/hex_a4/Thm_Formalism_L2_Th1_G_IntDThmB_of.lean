-- Prove2me | Theorems.hex_36.hex_a4.Thm_Formalism_L2_Th1_G_IntDThmB_of
-- name    : Formalism.L2.Th1.G.IntDThmB_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:15:36.572258+00:00
-- url     : https://prove2.me/theorems/36a4dfda-2a9f-4c59-aa5c-294989ac33a8
-- title:
--   G: Int DThm B of
-- statement:
--   The G construction uses the Int DThm B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/IntDThmBOf.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/IntDThmBOf.lean#L8-L17

import Definitions.hex_9a.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_IntDThmB
import Definitions.hex_d3.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Kernel
import Definitions.hex_98.hex_71.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_IntDThmBOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C

theorem Formalism.L2.Th1.G.IntDThmB_of (hI : IntAtD) (hC : ShapeCong) : IntDThmB := by sorry
