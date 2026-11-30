-- Prove2me | solution 1 for GlobalTheory.T.prod_rootPowerSum_map_galois_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:37:09.071811+00:00
-- url     : https://prove2.me/submissions/1f2b40cd-ec94-4aa7-9dc2-9b60755b2fec

import Mathlib
import Definitions.hex_53.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdRootPowerSumMapGaloisEq
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_98.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdRootPowerSumMapGaloisEqStatement
import Theorems.hex_c3.hex_6f.Thm_GlobalTheory_Shin_prod_rootSum_map_algEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (θ : AlgebraicClosure F' →* ℂ) (k : ℕ) (P : F'[X]), ∏ t : F' ≃ₐ[F] F', rootSum θ k (P.map (t : F' →+* F')) = ∏ j ∈ Finset.range (Module.finrank F F'), rootSum θ (k * Nat.card F ^ j) P := by
  first | (exact @GlobalTheory.Shin.prod_rootSum_map_algEquiv) | (exact GlobalTheory.Shin.prod_rootSum_map_algEquiv) | (intros; apply GlobalTheory.Shin.prod_rootSum_map_algEquiv  <;> assumption)
end _root_.GlobalTheory.T
