-- Prove2me | solution 1 for GlobalTheory.T.mem_towerUnionAdjoin_of_galois_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:30.483513+00:00
-- url     : https://prove2.me/submissions/c2315778-45da-4bae-9d3b-1dfe253a3e76

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTowerUnionAdjoinOfGaloisFixed
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_99.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTowerUnionAdjoinOfGaloisFixedStatement
import Theorems.hex_66.hex_07.Thm_GlobalTheory_K5_mem_towerAlg_of_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (x : (integralClosure (O0 p) Ω)), (∀ g ∈ ⨅ n, Gn T n, g (x : Ω) = x) → x ∈ towerAlg T := by
  first | exact @GlobalTheory.K5.mem_towerAlg_of_fixed | exact GlobalTheory.K5.mem_towerAlg_of_fixed | (intros; apply GlobalTheory.K5.mem_towerAlg_of_fixed <;> assumption)
end _root_.GlobalTheory.T
