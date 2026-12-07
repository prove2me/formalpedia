-- Prove2me | Theorems.hex_3e.hex_94.Thm_GlobalTheory_CompanionTheory_HalfInt_assemble
-- name    : GlobalTheory.CompanionTheory.HalfInt.assemble
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:21.792642+00:00
-- url     : https://prove2.me/theorems/3e9486d5-6bdd-5f5c-9fda-0d32edbf4332
-- title:
--   Half Int: assemble
-- statement:
--   The Half Int construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HalfIntegralEisensteinContinuation.lean#L58-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HalfIntegralEisensteinContinuation.lean#L58-L176

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_38.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfIntegralEisensteinContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3 Ad3.S Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt

theorem GlobalTheory.CompanionTheory.HalfInt.assemble (Q : ℂ → ℂ) (Tm : ℤ → ℂ → ℂ → ℂ)
    (hQd : DifferentiableOn ℂ Q (HP (1 / 4)))
    (hQb : ∀ b : ℝ, ∃ C : ℝ, ∀ s : ℂ, 1 / 4 < s.re → s.re ≤ b →
      ‖Q s‖ ≤ C * Real.exp (C * s.im ^ 2))
    (hd : ∀ (n : ℤ) (v : ℂ), 0 < v.im → DifferentiableOn ℂ (fun s => Tm n s v) (HP (1 / 4)))
    (hm : ∀ (n : ℤ), ∀ s ∈ HP (1 / 4), Measurable (Tm n s))
    (h0 : ∀ (n : ℤ) (s v : ℂ), v.im ≤ 0 → Tm n s v = 0)
    (hb : ∀ b : ℝ, ∃ (K : ℝ) (A : ℕ), 0 ≤ K ∧ ∀ (n : ℤ) (s v : ℂ), 1 / 4 < s.re → s.re ≤ b →
      0 < v.im → ‖Tm n s v‖ ≤
        K * Real.exp (K * s.im ^ 2) * (v.im ^ A + v.im⁻¹ ^ A) * (1 / (n : ℝ) ^ 2)) :
    ∃ Es : ℂ → ℂ → ℂ,
      (∀ s v : ℂ, 0 < v.im → Es s v = Q s * (v.im : ℂ) ^ (1 / 2 - s) + ∑' n : ℤ, Tm n s v) ∧
      (∀ s v : ℂ, 1 / 4 < s.re → Summable fun n : ℤ => Tm n s v) ∧
      (∀ v : ℂ, 0 < v.im → DifferentiableOn ℂ (fun s => Es s v) (HP (1 / 4))) ∧
      (∀ s ∈ HP (1 / 4), Measurable (Es s)) ∧
      ∀ b : ℝ, ∃ (C : ℝ) (A : ℕ), ∀ s v : ℂ, 1 / 4 < s.re → s.re ≤ b → 0 < v.im →
        ‖Es s v‖ ≤ C * Real.exp (C * s.im ^ 2) * (v.im ^ A + v.im⁻¹ ^ A) := by sorry
