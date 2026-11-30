-- Prove2me | solution 1 for GlobalTheory.T.exists_almostDualTraceData_towerUnionAdjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:25:13.977424+00:00
-- url     : https://prove2.me/submissions/0a14808a-5d45-40c2-bbeb-dc9579acbc94

import Mathlib
import Definitions.hex_95.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoin
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_af.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoinStatement
import Theorems.hex_c5.hex_71.Thm_GlobalTheory_AlmostEt_TrTower_exists_trData_towerAlg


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], p ≠ 2 → IsClo p Ω → ∀ (T : Tower p Ω) (F : Finset (integralClosure (O0 p) Ω)), ∃ (C : Subalgebra (O0 p) (integralClosure (O0 p) Ω)) (tr : (integralClosure (O0 p) Ω) → (integralClosure (O0 p) Ω)) (n : ℕ) (a b : Fin n → (integralClosure (O0 p) Ω)), (↑F : Set (integralClosure (O0 p) Ω)) ⊆ C ∧ IsTrData (towerAlg T) C tr a b (p : (integralClosure (O0 p) Ω)) := by
  first | exact @GlobalTheory.AlmostEt.TrTower.exists_trData_towerAlg | exact GlobalTheory.AlmostEt.TrTower.exists_trData_towerAlg | (intros; apply GlobalTheory.AlmostEt.TrTower.exists_trData_towerAlg <;> assumption)
end _root_.GlobalTheory.T
