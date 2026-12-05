-- Prove2me | Theorems.hex_13.hex_b3.Thm_UpperTheory_Lit_Bur_BlockEmb_blockW_mulVec_of_vanish
-- name    : UpperTheory.Lit.Bur.BlockEmb.blockW_mulVec_of_vanish
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:17:24.019669+00:00
-- url     : https://prove2.me/theorems/13b35469-22d2-55f2-ad11-eebfbbbd58dc
-- title:
--   Block Emb: block W mul Vec of vanish
-- statement:
--   The Block Emb construction uses the block W mul Vec of vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/BlockEmbedConjIsUnitaryEmbedding.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/BlockEmbedConjIsUnitaryEmbedding.lean#L26-L39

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

theorem UpperTheory.Lit.Bur.BlockEmb.blockW_mulVec_of_vanish {m r : ℕ} (s : Matrix (Fin m) (Fin m) ℂ) {y : Fin (2 * r + m + 1) → ℂ}
    (hy : ∀ a, y (bl m r a) = 0) : PI.UpqRep.blockW m r s *ᵥ y = y := by sorry
