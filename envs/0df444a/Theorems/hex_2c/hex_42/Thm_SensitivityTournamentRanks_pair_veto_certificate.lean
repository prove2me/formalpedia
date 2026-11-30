-- Prove2me | Theorems.hex_2c.hex_42.Thm_SensitivityTournamentRanks_pair_veto_certificate
-- name    : SensitivityTournamentRanks.pair_veto_certificate
-- status  : Proved
-- author  : @Igor Valuev
-- created : 2026-11-27T21:39:12.504862+00:00
-- url     : https://prove2.me/theorems/2c42f30d-e5dc-5109-b9dc-0b7726c6b7a8
-- title:
--   A linear threshold-certificate bound for tournament gates with a pair veto
-- statement:
--   Let a regular tournament have $K$ vertices, each carrying two natural-number input levels. A row must meet its ordinary quota and target thresholds. It also loses whenever both levels of an outgoing neighbor are at least $h$, where $h\le\ell(0)$. Then at every input the truth of “some row wins” is determined by at most $K+q+3$ threshold queries. Here $q$ is the allowed number of ordinary designated-socket guard failures.
-- source:
--   Original tournament certificate analysis for the Reach 2.15 mission. Uses the two-child guarded tournament model of the published 22-rank family, with the edge predicates specified here. https://prove2.me/theorems/735f6c78-5b75-4a99-ac8d-7de72c3b0046

import Definitions.hex_6b.hex_45.Def_SensitivityTournamentRankRules
open SensitivityTournamentRanks SensitivityTournamentRanks.PairVeto
open scoped Classical

theorem SensitivityTournamentRanks.pair_veto_certificate  {V : Type} [Fintype V] (G : Gate V) (h : ℕ) (ht : h≤G.lo 0)
    (orient : ∀ a b,a≠b → (G.arc a b ↔ ¬G.arc b a)) (d : ℕ)
    (deg : ∀ v,(Finset.univ.filter (G.arc v)).card≤d)
    (regular : 2*d+1≤Fintype.card V) (x : Input V) :
    ∃ U : Finset (Query V),U.card≤Fintype.card V+G.q+3 ∧
      ∀ y,agrees x y U → ((∃ v,win G h x v) ↔ ∃ v,win G h y v) := by sorry
