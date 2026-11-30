-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RestTerms_CoinvAboveTop_proof_4df83f60992a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T19:10:30.651892+00:00
-- url     : https://prove2.me/submissions/8a4a3280-0303-4dfd-8ec2-a03806276a8a

import Mathlib
import Definitions.hex_c7.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsCoinv
import Definitions.hex_76.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PCoinvAboveTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open MvPolynomial Finset Coinv
namespace GroundTheory.Heights₂.Heights.RestTerms
namespace CoinvAboveTop
theorem _root_.solution (h1 : CoinvPolynomialReduction.Statement)
    (h2 : CoinvIdealComponent.Statement) (h3 : CoinvStaircaseComponent.Statement) :
    CoinvAboveTop.Statement := by
  intro K _ _ f n d H hH hd
  obtain ⟨v, hv, hJ⟩ := h1 K f n H
  obtain ⟨Q, hQ, hcomp⟩ := h2 K f n (H - v) hJ d
  refine ⟨Q, hQ, ?_⟩
  have h0 : homogeneousComponent d v = 0 := (h3 K f n v hv).1 d hd
  have hHd : homogeneousComponent d H = H := by
    rw [homogeneousComponent_of_mem (mem_homogeneousSubmodule d H |>.mpr hH), if_pos rfl]
  rw [← hcomp, map_sub, h0, sub_zero, hHd]
end CoinvAboveTop
end GroundTheory.Heights₂.Heights.RestTerms
