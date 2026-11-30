-- Prove2me | solution 1 for GlobalTheory.T.finrank_range_map_idempotent_eq_rankAtStalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:03.838777+00:00
-- url     : https://prove2.me/submissions/61550305-05e5-45c8-add9-563200e219a1

import Mathlib
import Definitions.hex_fa.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMapIdempotentEqRankAtStalk
import Mathlib
import Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMapIdempotentEqRankAtStalkStatement
import Theorems.hex_da.hex_00.Thm_GlobalTheory_IdemRankStalk_finrank_range_map_eq_rankAtStalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] (n : ℕ) (P : Matrix (Fin n) (Fin n) A), P * P = P →
    ∀ (k : Type) [Field k] (g : A →+* k),
      Module.finrank k (LinearMap.range (P.map g).mulVecLin) =
        Module.rankAtStalk (LinearMap.range P.mulVecLin) (⟨RingHom.ker g, RingHom.ker_isPrime g⟩ : PrimeSpectrum A) := by
  first | (exact @GlobalTheory.IdemRankStalk.finrank_range_map_eq_rankAtStalk) | (exact GlobalTheory.IdemRankStalk.finrank_range_map_eq_rankAtStalk) | (intros; apply GlobalTheory.IdemRankStalk.finrank_range_map_eq_rankAtStalk  <;> assumption)
end _root_.GlobalTheory.T
