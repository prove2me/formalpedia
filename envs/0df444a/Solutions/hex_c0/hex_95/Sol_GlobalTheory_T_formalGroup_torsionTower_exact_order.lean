-- Prove2me | solution 1 for GlobalTheory.T.formalGroup_torsionTower_exact_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:48.642187+00:00
-- url     : https://prove2.me/submissions/e031602c-0b29-445f-947b-05ead5af52f6

import Mathlib
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupTorsionTowerExactOrder
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_7e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupTorsionTowerExactOrderStatement
import Theorems.hex_dc.hex_f1.Thm_GlobalTheory_ConvSer_tower_exact_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (p : ℕ) [Fact p.Prime] (F : FormalGroup K), Intg F.toPowerSeries → ∀ t : ℕ → K, (∀ n, ‖t n‖ < 1) → t 0 = 0 → t 1 ≠ 0 → (∀ n, ev1 (nMul F p) (t (n + 1)) = t n) → (∀ n j, ev1 (nMul F (p * j)) (t (n + 1)) = ev1 (nMul F j) (t n)) ∧ (∀ n m j, ev1 (nMul F (p ^ m * j)) (t (n + m)) = ev1 (nMul F j) (t n)) ∧ ∀ n i j, ev1 (nMul F i) (t n) = ev1 (nMul F j) (t n) ↔ i ≡ j [MOD p ^ n] := by
  first | exact @GlobalTheory.ConvSer.tower_exact_order | exact GlobalTheory.ConvSer.tower_exact_order | (intros; apply GlobalTheory.ConvSer.tower_exact_order <;> assumption)
end _root_.GlobalTheory.T
