-- Prove2me | solution 1 for GlobalTheory.SmallBallProd.cmp_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:02.708367+00:00
-- url     : https://prove2.me/submissions/ebcebc79-23d7-4c43-b0c4-d8318d171707

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_52.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdSmallBallAsymptotics
import Theorems.hex_aa.hex_de.Thm_GlobalTheory_SmallBallProd_cmp_right
import Theorems.hex_b7.hex_2a.Thm_GlobalTheory_SmallBallProd_prod_swap_level
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.SmallBallProd
namespace GlobalTheory.SmallBallProd
theorem _root_.solution {X X' Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    [MeasurableSpace Y']
    (ν : Measure X) (ν' : Measure X') (μ : Measure Y) (μ' : Measure Y') [SFinite ν] [SFinite ν']
    [SFinite μ] [SFinite μ']
    (σ : X → ℝ) (σ' : X' → ℝ) (ρ : Y → ℝ) (ρ' : Y' → ℝ) (hσ : Measurable σ) (hσ' : Measurable σ')
    (hρ : Measurable ρ) (hρ' : Measurable ρ')
    (σ0 : ∀ x, 0 ≤ σ x) (ρ0 : ∀ y, 0 ≤ ρ y) (ρ0' : ∀ y, 0 ≤ ρ' y)
    (a b a' b' : ENNReal) (r : ℝ) (hr : 0 ≤ r)
    (h1 : ∀ s, 0 ≤ s → s ≤ r → a' * ν {y | Real.sqrt (σ y) ≤ s} ≤ b' * ν' {y | Real.sqrt (σ' y) ≤ s})
    (h2 : ∀ s, 0 ≤ s → s ≤ r → a * μ {y | Real.sqrt (ρ y) ≤ s} ≤ b * μ' {y | Real.sqrt (ρ' y) ≤ s}) :
    a' * a * (ν.prod μ) {x | Real.sqrt (σ x.1 + ρ x.2) ≤ r}
      ≤ b' * b * (ν'.prod μ') {x | Real.sqrt (σ' x.1 + ρ' x.2) ≤ r} := by
  have e1 := cmp_right ν μ μ' σ ρ ρ' hσ hρ hρ' σ0 ρ0 a b r hr h2
  have e2 := cmp_right μ' ν ν' ρ' σ σ' hρ' hσ hσ' ρ0' σ0 a' b' r hr h1
  calc a' * a * (ν.prod μ) {x | Real.sqrt (σ x.1 + ρ x.2) ≤ r}
      = a' * (a * (ν.prod μ) {x | Real.sqrt (σ x.1 + ρ x.2) ≤ r}) := by ring
    _ ≤ a' * (b * (ν.prod μ') {x | Real.sqrt (σ x.1 + ρ' x.2) ≤ r}) := by gcongr a' * ?_
    _ = b * (a' * (μ'.prod ν) {x | Real.sqrt (ρ' x.1 + σ x.2) ≤ r}) := by
        rw [prod_swap_level ν μ' σ ρ' hσ hρ' r]; ring
    _ ≤ b * (b' * (μ'.prod ν') {x | Real.sqrt (ρ' x.1 + σ' x.2) ≤ r}) := by gcongr b * ?_
    _ = b' * b * (ν'.prod μ') {x | Real.sqrt (σ' x.1 + ρ' x.2) ≤ r} := by
        rw [prod_swap_level ν' μ' σ' ρ' hσ' hρ' r]; ring
end GlobalTheory.SmallBallProd
