-- Prove2me | Theorems.hex_05.hex_93.Thm_Kahana2026_target_sharp
-- name    : Kahana2026.target_sharp
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:31:02.963481+00:00
-- url     : https://prove2.me/theorems/05932670-d5f2-564b-aecc-d4fd1b6423d4
-- title:
--   Proposition 1 (necessity): no bound below the target guarantees Prop1 and RRS
-- statement:
--   For 0 <= lambda < tau_i there is a nonnegative instance with two alternatives per issue and the same issue maxima for player i, and an outcome c with u_i(c) >= lambda that violates Prop1 or RRS for i.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Proposition 1

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib

namespace Kahana2026

open Finset

theorem target_sharp {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u0 : I → (t : Fin m) → A t → ℝ) (hu0 : ∀ i t a, 0 ≤ u0 i t a) (i : I) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (hlam : lam < tau u0 i) :
    ∃ u : I → Fin m → Fin 2 → ℝ, (∀ j t a, 0 ≤ u j t a) ∧ (∀ t, peak u i t = peak u0 i t) ∧
      ∃ c : Outcome (fun _ : Fin m => Fin 2), lam ≤ util u i c ∧ ¬ (Prop1At u i c ∧ RRSAt u i c) := by
  sorry

end Kahana2026
