-- Prove2me | Theorems.hex_27.hex_6a.Thm_GlobalTheory_ProductChart_eventually_ball_subset
-- name    : GlobalTheory.ProductChart.eventually_ball_subset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:18:55.948402+00:00
-- url     : https://prove2.me/theorems/276a6b87-fada-5277-a2b8-05a4178adb65
-- title:
--   Product Chart: eventually ball subset
-- statement:
--   The Product Chart construction uses the eventually ball subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L326-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L326-L405

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
open scoped Matrix.Norms.Frobenius
open GlobalTheory.NearUnitaryExp
variable {n : ℕ}
variable {ε : Fin n → Bool}
open Metric Filter Topology

theorem GlobalTheory.ProductChart.eventually_ball_subset {s lam : ℝ} {E : Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ}
    (hG : ∀ i, inG ε (E i)) (hE : ∀ i j, ip (E i) (E j) = if i = j then 1 else 0) (hs : 0 ≤ s)
    (Θ : EuclideanSpace ℝ (Fin (n ^ 2)) → UJ ε)
    (hΘ : ∀ y, uMat (Θ y) = (List.ofFn fun i => NormedSpace.exp (y i • E i)).prod)
    (t : EuclideanSpace ℝ (Fin (n ^ 2))) (ht : ∀ i, |t i| ≤ s)
    (hl : lam < 1 - n * (Real.exp (2 * n ^ 2 * s) - 1)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ g : UJ ε, ‖uMat g - 1‖ ≤ lam * r → Θ t * g ∈ Θ '' closedBall t r := by sorry
