-- Prove2me | Theorems.hex_24.hex_b8.Thm_GlobalTheory_DetExpP_det_half_one_add_hypMat
-- name    : GlobalTheory.DetExpP.det_half_one_add_hypMat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:59.546981+00:00
-- url     : https://prove2.me/theorems/24b86d07-b67a-54bc-a667-3c87db013691
-- title:
--   Det Exp P: det half one add hyp Mat
-- statement:
--   The Det Exp P construction uses the det half one add hyp Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoshProductDet.lean#L38-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoshProductDet.lean#L38-L101

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvd
import Definitions.hex_33.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtLogCosh
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
import Definitions.hex_98.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshProductDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
open GlobalTheory GlobalTheory.DetExpP

theorem GlobalTheory.DetExpP.det_half_one_add_hypMat (p q : ℕ) (t : ℕ → ℝ) (ht : ∀ i, min p q ≤ i → t i = 0) :
    ((2 : ℂ)⁻¹ • (1 + GlobalTheory.FockDecay.hypMat p q t 2)).det =
      (((∏ i ∈ Finset.range (min p q), Real.cosh (t i)) ^ 2 : ℝ) : ℂ) := by sorry
