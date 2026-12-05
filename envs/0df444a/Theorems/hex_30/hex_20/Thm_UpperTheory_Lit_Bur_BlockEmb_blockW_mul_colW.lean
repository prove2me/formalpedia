-- Prove2me | Theorems.hex_30.hex_20.Thm_UpperTheory_Lit_Bur_BlockEmb_blockW_mul_colW
-- name    : UpperTheory.Lit.Bur.BlockEmb.blockW_mul_colW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:17:59.922115+00:00
-- url     : https://prove2.me/theorems/3020762a-f733-5a43-840c-3f6f5835637b
-- title:
--   Block Emb: block W mul col W
-- statement:
--   The Block Emb construction uses the block W mul col W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/BlockEmbedConjIsUnitaryEmbedding.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/BlockEmbedConjIsUnitaryEmbedding.lean#L11-L24

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_54.hex_7d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BlockEmbedConjIsUnitaryEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BlockEmb
open PI.UpqRep PI.HwUniqW

theorem UpperTheory.Lit.Bur.BlockEmb.blockW_mul_colW {m r : ℕ} (s : Matrix (Fin m) (Fin m) ℂ) :
    PI.UpqRep.blockW m r s * colW m r = colW m r * s := by sorry
