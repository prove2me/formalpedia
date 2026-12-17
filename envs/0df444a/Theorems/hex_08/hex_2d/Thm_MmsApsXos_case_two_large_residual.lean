-- Prove2me | Theorems.hex_08.hex_2d.Thm_MmsApsXos_case_two_large_residual
-- name    : MmsApsXos.case_two_large_residual
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:07:37.428788+00:00
-- url     : https://prove2.me/theorems/082d848e-cd6d-56e8-aae2-f829a9d2a398
-- title:
--   Allocation after a matching leaves a positive fraction of agents
-- statement:
--   Fix $a=2751/10000$ and a positive constant $\varepsilon$. For all sufficiently large $n$, consider $n$ XOS agents and at least $n$ goods. Join an agent to an item if its singleton value is at least $a$ times that agent’s APS. If a maximal matching leaves at least $\varepsilon n$ agents unmatched, a full allocation exists with
--
--   $$v_i(P_i)\ge a\,\mathrm{APS}_i\quad\text{for every }i.$$
--
--   This is the positive-residual case of Claim D.1, specialized to one threshold above $11/40$.
-- source:
--   U. Feige and V. Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, https://arxiv.org/abs/2605.08859v1, Claim D.1, case 2, p. 55

import Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares
import Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite
open Finset MmsApsXos

theorem MmsApsXos.case_two_large_residual (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (m : ℕ), n ≤ m → ∀ (v : Fin n → Finset (Fin m) → ℝ),
    (∀ i, DSICHardRev.IsXOS (v i)) → ∀ M : Finset (Fin n × Fin m), IsMaximalMatching (fun (i : Fin n) (e : Fin m) => (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i {e}) M →
      (M.card : ℝ) ≤ (1-ε)*n → ∃ P : Fin m → Fin n, ∀ i, (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i (AnyPriceShare.Bidding.allocBundle P i) := by sorry
