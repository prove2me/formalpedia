-- Prove2me | Theorems.hex_3f.hex_c9.Thm_StableMSR_Recovery_exact_recovery_of_initialized_separator_traversal
-- name    : StableMSR.Recovery.exact_recovery_of_initialized_separator_traversal
-- status  : Proved
-- author  : @lreyzin
-- created : 2026-11-24T02:37:10.034799+00:00
-- url     : https://prove2.me/theorems/3fc98707-133d-497a-8a6a-6edbf5c1f08e
-- title:
--   The initialized geometry and separator traversal suffice for all of Theorem 1.1
-- statement:
--   Assuming only the explicit source contract for the geometry call, separator traversal and concluding component requests, the deterministic exact-recovery theorem follows for every fixed stability factor greater than one, with the original RAM quantifiers and the fifth-power dependence near one.
-- source:
--   Ravichandran and Reyzin, Exact Sum-of-Radii Clustering under Any Constant Stability, Appendix A.6, pp. 21–22, https://arxiv.org/abs/2611.03547. Quantitative implementation lemma for the mission’s dense regional circuit.

import Definitions.hex_71.hex_9b.Def_StableMSR_InitializedSeparatorTraversal
import Definitions.hex_fc.hex_a9.Def_StableMSR_Recovery_Execution
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open StableMSR.Recovery StableMSR.Recovery.Compiler StableMSR.Recovery.OracleQueries StableMSR.Recovery.WindowCSP StableMSR.Recovery.SingleCircuit StableMSR.Recovery.SingleRAM StableMSR.Recovery.SingleWindows StableMSR.Recovery.NativeWriter StableMSR.Recovery.NativeWriter.Relative StableMSR.Recovery.NativeWriter.Production StableMSR.Recovery.NativeWriter.Production.Candidates StableMSR.Recovery.NativeWriter.Production.Candidates.IntegerGeometry
open scoped Classical
open StableMSR.Recovery.NativeWriter.Production.Candidates.IntegerGeometry.Canonical StableMSR.Recovery.NativeWriter.Production.Candidates.IntegerGeometry.Canonical.CandidateRAM

theorem StableMSR.Recovery.exact_recovery_of_initialized_separator_traversal (traversal:Logical.MiddleCorrect) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 1 < γ → ∃ ε₀ : ℚ, 0 < ε₀ ∧ ε₀ < 1 ∧
        (if γ < 2 then (γ - 1) / 2 ≤ (ε₀ : ℝ) ∧ (ε₀ : ℝ) < γ - 1
         else ε₀ = 1 / 2) ∧
        ((γ < 2 → (parameterEnvelope (ε₀ : ℝ) : ℝ) ≤ C / (γ - 1) ^ 5)) ∧
        ∃ P : MinSumFPT.Program, DeterministicProgram P ∧
          ∀ (n k : ℕ) (d : Point n → Point n → ℝ),
            1 ≤ k → k ≤ n → IsMetricArray d →
            RecoversWithin P n k d γ (a * n ^ (b * parameterEnvelope (ε₀ : ℝ))) := by sorry
