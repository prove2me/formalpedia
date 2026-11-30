-- Prove2me | Theorems.hex_3d.hex_a3.Thm_P2M_PositivityTheory_RgBcC_LfSt_Kchain_KcInv_isOpen_GLs__18eb2cf44c77
-- name    : P2M_PositivityTheory_RgBcC_LfSt_Kchain_KcInv_isOpen_GLs__18eb2cf44c77
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:19.608+00:00
-- url     : https://prove2.me/theorems/3da31990-cd79-5363-9cfa-3357f621bb91
-- title:
--   P2 M Positivity Theory Rg Bc C Lf St Kchain Kc Inv is Open GLs  18eb2cf44c77: P2 M Positivity Theory Rg Bc C Lf St Kchain Kc Inv is Open GLs  18eb2cf44c77
-- statement:
--   The P2 M Positivity Theory Rg Bc C Lf St Kchain Kc Inv is Open GLs  18eb2cf44c77 construction uses the P2 M Positivity Theory Rg Bc C Lf St Kchain Kc Inv is Open GLs  18eb2cf44c77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/InvContDiffOn.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/InvContDiffOn.lean#L48-L49

import Definitions.hex_4a.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_KchainSt
import Definitions.hex_90.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_InvContDiffOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate ComplexOrder
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.Kchain PositivityTheory.RgBcC.LfSt.Kchain.KcInv
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.Kchain
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

theorem P2M_PositivityTheory_RgBcC_LfSt_Kchain_KcInv_isOpen_GLs__18eb2cf44c77 : IsOpen (GLs n) := by sorry

alias «PositivityTheory».«RgBcC».«LfSt».«Kchain».«KcInv».«isOpen_GLs'» := P2M_PositivityTheory_RgBcC_LfSt_Kchain_KcInv_isOpen_GLs__18eb2cf44c77
