-- Prove2me | Theorems.hex_47.hex_cf.Thm_MindUploadSampling_bounded_affine_followup_collision_iff
-- name    : MindUploadSampling.bounded_affine_followup_collision_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T08:34:22.449524+00:00
-- url     : https://prove2.me/theorems/47cfb933-03f3-5280-8c9b-3367f2de8020
-- title:
--   When a schedule of delayed observations can break an initial-state ambiguity
-- statement:
--   Two possible pasts allow initial scalar states in intervals $[a_1,b_1]$ and $[a_2,b_2]$ with $a_1\le a_2$. The future evolution and inputs are shared. At sample $i$, a state $x$ yields a noiseless value $f_i+s_ix$, where $s_i\ge0$, and the independent coordinatewise error bound is $\varepsilon_i\ge0$. Choose one initial state for each past; it must be used consistently across all samples. Prove that there exists a single observation vector compatible with both pasts if and only if
--   $$s_i(a_2-b_1)\le2\varepsilon_i\quad\text{for every sample }i.$$
--
--   For the one-pole model, $s_i=\gamma^{t_i}$ with $0<\gamma<1$. If time zero is observed and all error bounds are the same, later samples cannot break the initial ambiguity in this worst-case error model. With varying precision, a later sample breaks an ambiguity exactly when its separation exceeds its own doubled error bound. “Independent coordinatewise” refers to the allowed error box, not to a probability assumption. These are deterministic guarantees, not conclusions about averaging probabilistic noise.
-- source:
--   mind-upload.com Research guide, “Six experiments built from the literature,” item 2 (R03–R04) on sampling and noise, https://mind-upload.com/action.html ; one-pole antecedent https://prove2.me/theorems/3fec00af-5821-56c4-ac3f-f3c74d895d94 ; autoregressive observation model background: Friedrich, Zhou and Paninski (2017), eqs. (1)–(2), https://doi.org/10.1371/journal.pcbi.1005423 . The finite bounded-error schedule is an idealization, not a statement from the cited article.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MindUploadSampling
theorem bounded_affine_followup_collision_iff
    (N : Nat) (a₁ b₁ a₂ b₂ : ℝ)
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (ho : a₁ ≤ a₂)
    (s f ε : Fin N → ℝ) (hs : ∀ i, 0 ≤ s i) (hε : ∀ i, 0 ≤ ε i) :
    (∃ (x₁ x₂ : ℝ) (y : Fin N → ℝ),
      (a₁ ≤ x₁ ∧ x₁ ≤ b₁) ∧ (a₂ ≤ x₂ ∧ x₂ ≤ b₂) ∧
      ∀ i, |y i - (f i + s i * x₁)| ≤ ε i ∧ |y i - (f i + s i * x₂)| ≤ ε i) ↔
    ∀ i, s i * (a₂ - b₁) ≤ 2 * ε i := by sorry
end MindUploadSampling
