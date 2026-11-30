-- Prove2me | solution 1 for GlobalTheory.HTPair.QuotIsog.s_res_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:08.475313+00:00
-- url     : https://prove2.me/submissions/985a55f9-6e21-4c04-ac46-1e85d71b7618

import Mathlib
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_39.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivSubgroupQuotientTowerRSEqSRes
import Theorems.hex_f0.hex_10.Thm_GlobalTheory_PDiv_map_mulBy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTPair GlobalTheory.HTPair.QuotIsog
variable {p : ℕ} {O : Type} [CommRing O] {G H : PDivGroup p O} (τ : QuotTower G)
namespace GlobalTheory.HTPair.QuotIsog
theorem _root_.solution (m : ℕ) (b : τ.B m) : τ.s m (G.res m (τ.j m b)) = mulBy O _ p b := by
  apply j_injective τ m
  rw [τ.j_s, G.mulP_res, map_mulBy]
end GlobalTheory.HTPair.QuotIsog
