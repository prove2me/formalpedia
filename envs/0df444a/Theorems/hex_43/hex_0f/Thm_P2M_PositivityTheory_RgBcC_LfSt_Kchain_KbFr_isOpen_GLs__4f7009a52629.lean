-- Prove2me | Theorems.hex_43.hex_0f.Thm_P2M_PositivityTheory_RgBcC_LfSt_Kchain_KbFr_isOpen_GLs__4f7009a52629
-- name    : P2M_PositivityTheory_RgBcC_LfSt_Kchain_KbFr_isOpen_GLs__4f7009a52629
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:20.772825+00:00
-- url     : https://prove2.me/theorems/430fc345-4512-588b-b265-d45ce872c0b5
-- title:
--   P2 M Positivity Theory Rg Bc C Lf St Kchain Kb Fr is Open GLs  4f7009a52629: P2 M Positivity Theory Rg Bc C Lf St Kchain Kb Fr is Open GLs  4f7009a52629
-- statement:
--   The P2 M Positivity Theory Rg Bc C Lf St Kchain Kb Fr is Open GLs  4f7009a52629 construction uses the P2 M Positivity Theory Rg Bc C Lf St Kchain Kb Fr is Open GLs  4f7009a52629 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/HasDerivAtFderivLine.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/HasDerivAtFderivLine.lean#L18-L19

import Definitions.hex_b5.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_KbCurve
import Definitions.hex_30.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_HasDerivAtFderivLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter
open scoped ContDiff Topology
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.Kchain PositivityTheory.RgBcC.LfSt.Kchain.KbFr
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.Kchain PositivityTheory.RgBcC.LfSt.Kchain.KbBase
  PositivityTheory.RgBcC.LfSt.Kchain.KbCurve
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem P2M_PositivityTheory_RgBcC_LfSt_Kchain_KbFr_isOpen_GLs__4f7009a52629 : IsOpen (GLs n) := by sorry

alias «PositivityTheory».«RgBcC».«LfSt».«Kchain».«KbFr».«isOpen_GLs'» := P2M_PositivityTheory_RgBcC_LfSt_Kchain_KbFr_isOpen_GLs__4f7009a52629
