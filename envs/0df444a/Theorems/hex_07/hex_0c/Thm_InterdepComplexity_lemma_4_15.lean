-- Prove2me | Theorems.hex_07.hex_0c.Thm_InterdepComplexity_lemma_4_15
-- name    : InterdepComplexity.lemma_4_15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:21:08.038899+00:00
-- url     : https://prove2.me/theorems/070cba86-89aa-5c1d-b4b2-ee09bb898458
-- title:
--   Lemma 4.15: for $n=2$, an $\alpha$-approximate mechanism exists iff there is no $\alpha$-conflict pair (three settings)
-- statement:
--   Let $n=2$, $\rho$ a ratio collection ($\rho_i(s)\in(0,1]$, some agent with ratio 1 at each profile), $\sigma$ any signal orderings, $\alpha\ge1$. Then: there is $x\in TD(\sigma)$ with $R(\rho,x)\le\alpha$ iff there is no $\alpha$-deterministic conflict pair; there is $x\in T(\sigma)$ with $R_C(\rho,x)\le\alpha$ iff there is no $\alpha$-cost conflict pair; there is $x\in T(\sigma)$ with $R_V(\rho,x)\le\alpha$ iff there is no $\alpha$-value conflict pair.
--
--   Differences from the source:
--   - reading: "there exists an $\alpha$-approximate in the deterministic (resp. cost or value) setting" (noun missing) → $\exists x\in TD(\sigma)$ with $R\le\alpha$ (resp. $x\in T(\sigma)$ with $R_C\le\alpha$, $R_V\le\alpha$); reason: the proof (pp. 22–25) builds exactly these mechanisms
--   - generalization: $(\rho,\sigma)$ induced by value or cost functions → any ratio collection $\rho$ and any relations $\sigma$, with $\prec$ the reachability of the constraint graph of $\sigma$; reason: the proof uses only that one of $\rho_1(s),\rho_2(s)$ is $1$ and the monotonicity constraints along arcs
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 4.15, p. 22 (PDF 23)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity

/-- **Lemma 4.15** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Lemma 4.15, p. 22 (PDF 23)). When `n = 2`, for all `α ≥ 1`, there exists an
`α`-approximate mechanism in the deterministic (resp. cost or value) setting if and only if
there is no `α`-deterministic (resp. `α`-cost or `α`-value) conflict pair. Three equivalences:
`∃ x ∈ TD(σ), R(ρ, x) ≤ α`; `∃ x ∈ T(σ), R_C(ρ, x) ≤ α`; `∃ x ∈ T(σ), R_V(ρ, x) ≤ α`.

**Formalization Note.** The missing noun ("an `α`-approximate [mechanism]") is read as above.
Stated for every collection of performance ratios (`ρ_i(s) ∈ (0,1]`, some agent with ratio `1`
at each profile; the ratios of value or cost functions are such) and every collection of
relations `σ` (the orderings induced by values or costs are a special case); `≺` is reachability
in the constraint graph of `σ` (`Prec`). -/
theorem lemma_4_15 {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (hρ : IsRatioCollection ρ)
    (σ : SignalOrders 2 k) (α : ℝ) (hα : 1 ≤ α) :
    ((∃ x ∈ detTruthful σ, ratioD ρ x ≤ α) ↔ ¬ ∃ a b, IsDetConflictPair ρ σ α a b) ∧
    ((∃ x ∈ truthfulPolytope σ, ratioC ρ x ≤ α) ↔ ¬ ∃ a b, IsCostConflictPair ρ σ α a b) ∧
    ((∃ x ∈ truthfulPolytope σ, ratioV ρ x ≤ α) ↔
      ¬ ∃ a b, IsValueConflictPair ρ σ α a b) := by sorry

end InterdepComplexity
