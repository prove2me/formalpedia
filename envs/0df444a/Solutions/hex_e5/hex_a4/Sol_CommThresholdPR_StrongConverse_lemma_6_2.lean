-- Prove2me | solution 1 for CommThresholdPR.StrongConverse.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:36:09.666107+00:00
-- url     : https://prove2.me/submissions/f98d88d5-c618-4fb8-9db8-107258a37473

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto
import Theorems.hex_c9.hex_e7.Thm_CommThresholdPR_StrongConverse_lemma_6_1
import Theorems.hex_86.hex_1f.Thm_CommThresholdPR_StrongConverse_lemma_4_3

-- ===== inlined module L62 =====

/-! # CT.L62 — milestone `lemma_6_2` (local name `ct_lemma_6_2`) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

/-- The error of a fixed protocol is affine in the input law, hence `tv`-Lipschitz. -/
theorem l62_error_tv {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (g : TotalRelation X Y A B) (π : Protocol X Y A B) (ν μ : PMF (X × Y)) :
    |protocolError g ν π - protocolError g μ π| ≤ tv ν μ := by
  unfold protocolError lawError Protocol.law
  rw [prob_bind, prob_bind]
  exact abs_expect_sub_le_tv ν μ _ (fun _ => prob_nonneg _ _) (fun _ => prob_le_one _ _)

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem solution {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n)
    (R p ε : ℝ) (hsetup : e.Setup R p ε) :
    ∃ σ : Protocol X Y A B, σ.cost = 0 ∧ σ.info e.μ = 0 ∧
      protocolError e.g e.μ σ ≤ ε + delta n p + 2 * Real.sqrt (Real.log 2 *
        (R + Real.logb 2 (1 / p) / n *
          (2 + logOutput A B / (-Real.logb 2 (1 - ε))))) := by
  obtain ⟨h1, h2, h3, h4⟩ := lemma_4_3 hn e R p ε hsetup
  obtain ⟨σ, hc, herr⟩ := lemma_6_1 e.g (e.q hn) h4
  refine ⟨σ, hc, info_eq_zero_of_cost_eq_zero σ hc _, ?_⟩
  have htv : tv ((e.q hn).map (fun z => (z.x, z.y))) e.μ ≤ delta n p := by
    have h := pinsker _ _ _ h2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have heq : Real.log 2 / 2 * (Real.logb 2 (1 / p) / n) =
        Real.log 2 / (2 * n) * Real.logb 2 (1 / p) := by
      field_simp
    rw [heq] at h
    exact h
  have hsq : Real.sqrt (Real.log 2 * infoSum (e.q hn)) ≤ Real.sqrt (Real.log 2 *
        (R + Real.logb 2 (1 / p) / n * (2 + logOutput A B / (-Real.logb 2 (1 - ε))))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h3 (Real.log_pos one_lt_two).le)
  have hab := l62_error_tv e.g σ ((e.q hn).map (fun z => (z.x, z.y))) e.μ
  rw [abs_le] at hab
  linarith

