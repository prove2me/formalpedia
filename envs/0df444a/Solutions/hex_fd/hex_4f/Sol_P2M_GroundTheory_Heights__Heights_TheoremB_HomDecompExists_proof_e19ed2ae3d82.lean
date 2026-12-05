-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_HomDecompExists_proof_e19ed2ae3d82
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:20:50.443318+00:00
-- url     : https://prove2.me/submissions/569d9936-0af8-44ea-9877-4046f762aadb

import Mathlib
import Definitions.hex_99.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsHomDecomp
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_2b.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PHomDecompExists
import Theorems.hex_ad.hex_21.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CoinvAboveTop_full_bbf36404d2ce

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
theorem solution : HomDecompExists.Statement := by
  intro d F hF
  obtain ⟨Q, hQ, hsum⟩ := RestTerms.CoinvAboveTop.full ℚ d.f d.N (d.D + 1) F hF
    (by simp [RestTerms.Coinv.coinvTop, IndexData.D, RestTerms.topDegree])
  refine ⟨Q, hF, fun k _ τ => hQ k τ, ?_⟩
  rw [RestTerms.IsPowerSumDecomposition, hsum]
  rfl
