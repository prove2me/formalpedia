-- Prove2me | Theorems.hex_31.hex_17.Thm_Formalism_L2_Th1_G_IntDThmBGauss_of
-- name    : Formalism.L2.Th1.G.IntDThmBGauss_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:24:08.192808+00:00
-- url     : https://prove2.me/theorems/3117d542-a5fd-4fed-9516-9023638b9c23
-- title:
--   G: Int DThm BGauss of
-- statement:
--   The G construction uses the Int DThm BGauss of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/IntDBG.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/IntDBG.lean#L8-L18

import Definitions.hex_e4.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_IntDThmBGauss
import Definitions.hex_d3.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Kernel
import Definitions.hex_36.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_IntDBG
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

theorem Formalism.L2.Th1.G.IntDThmBGauss_of (hI : IntAtD) (hC : ShapeCong) : IntDThmBGauss := by sorry
