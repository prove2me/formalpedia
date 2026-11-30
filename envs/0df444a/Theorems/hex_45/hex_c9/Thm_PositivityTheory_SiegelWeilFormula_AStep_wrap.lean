-- Prove2me | Theorems.hex_45.hex_c9.Thm_PositivityTheory_SiegelWeilFormula_AStep_wrap
-- name    : PositivityTheory.SiegelWeilFormula.AStep.wrap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:37:24.186488+00:00
-- url     : https://prove2.me/theorems/45c9acd5-67e1-5ab5-8008-58d4e09a5c2c
-- title:
--   AStep: wrap
-- statement:
--   The AStep construction uses the wrap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L85-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/IsExtAtOfDiff.lean#L85-L122

import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_85.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_IsExtAtOfDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep

theorem PositivityTheory.SiegelWeilFormula.AStep.wrap (U : Set ℂ) (p : Polynomial ℂ) (e h : ℂ → ℂ) (t : ℝ) (s₀ c : ℂ) (hU : IsOpen U) (hR : IsRightDomain U)
    (hs : s₀ ∈ U) (hp : p ≠ 0) (he : DifferentiableOn ℂ e U) (heq : ∀ z : ℂ, t < z.re → e z = p.eval z * h z)
    (hlow : ∀ j < p.rootMultiplicity s₀, iteratedDeriv j e s₀ = 0)
    (htop : iteratedDeriv (p.rootMultiplicity s₀) e s₀ =
      iteratedDeriv (p.rootMultiplicity s₀) (fun z => p.eval z) s₀ * c) : HolValueAt h s₀ c := by sorry
