-- Prove2me | Theorems.hex_26.hex_ae.Thm_PositivityTheory_KB_CentralizerFixed_continuousOn_pullback_centralScaling_simplexParam
-- name    : PositivityTheory.KB.CentralizerFixed.continuousOn_pullback_centralScaling_simplexParam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:11.802288+00:00
-- url     : https://prove2.me/theorems/26ae611d-b745-52b7-a67e-57f2971af4ee
-- title:
--   Centralizer Fixed: continuous On pullback central Scaling simplex Param
-- statement:
--   The Centralizer Fixed construction uses the continuous On pullback central Scaling simplex Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L165-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L165-L179

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ} (v : InfinitePlace L → ℝ) (ω : Form (HS L N) q)
variable {v ω}

theorem PositivityTheory.KB.CentralizerFixed.continuousOn_pullback_centralScaling_simplexParam (hmem : ∀ (y : Fin (q + 1) → Pos L N) (t : Fin q → ℝ), (∀ j, 0 ≤ t j) → ∑ j, t j ≤ 1 →
      (y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1) ∈ Pos L N)
    (F1 : ContinuousOn (fun p : ℝ × HS L N => pb (sc (p.1 • v)) ω p.2) (Set.univ ×ˢ Pos L N))
    (y : Fin (q + 1) → Pos L N) : ContinuousOn (fun p : ℝ × (Fin q → ℝ) =>
      pb (sc (p.1 • v)) ω ((y 0).1 + ∑ j, p.2 j • ((y j.succ).1 - (y 0).1))
        (fun j => (y j.succ).1 - (y 0).1)) (Set.univ ×ˢ Smp q) := by sorry
