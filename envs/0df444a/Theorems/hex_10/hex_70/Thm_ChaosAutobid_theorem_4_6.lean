-- Prove2me | Theorems.hex_10.hex_70.Thm_ChaosAutobid_theorem_4_6
-- name    : ChaosAutobid.theorem_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:32.30148+00:00
-- url     : https://prove2.me/theorems/1070ffa6-dff1-5068-827a-15cd4398203b
-- title:
--   Theorem 4.6 — Devaney chaos of the entropic dynamics (7) on a compact invariant set Λ for the instances V = [[1,1/k],[1/k,1]]
-- statement:
--   **Theorem 4.6.** For every $k > 1$ (the instances $V = \begin{pmatrix}1 & 1/k\\ 1/k & 1\end{pmatrix}$, an infinite class) there is a learning rate $\eta > 0$ such that the diagonal is invariant under (7), with diagonal map $F$, and there is a nonempty compact set $\Lambda \subseteq (0, \infty)$ with $F(\Lambda) \subseteq \Lambda$ on which $F$ exhibits Devaney chaos (Definition A.4 on $\Lambda$): $F$ has sensitive dependence on initial conditions on $\Lambda$, is topologically transitive on $\Lambda$, and its periodic points are dense in $\Lambda$. In particular $F$ is sensitive to initial conditions.
--
--   Differences from the source:
--   - reading: Devaney chaos 'on an attractor Λ' → on a nonempty compact set Λ ⊆ (0, ∞) with F(Λ) ⊆ Λ; reason: the paper never defines 'attractor'; Appendix A.4 (p. 28, PDF 30) obtains Λ from a conjugacy with the shift, an invariant Cantor set, which is not in general an attractor; positivity keeps Λ among multipliers
--   - generalization: there is an infinite class of autobidding instances → every instance V = [[1, 1/k], [1/k, 1]] with k > 1, with a learning rate η > 0 depending on k; reason: the class of Theorem 4.5's instances; every member of the infinite family is covered, which implies the printed existence
--   - reading: 'the dynamical system (7) exhibits Devaney chaos' → the diagonal is invariant under (7) with map F (`rickerDiag`), and F satisfies Definition A.4 relativized to Λ; reason: Theorem 4.5 recovers the Ricker model on the diagonal; Definitions A.2–A.4 are stated for an interval and are applied on Λ
--   - encoding: Definitions A.2–A.4 (sensitivity with k ≥ 1 and ≥ ν; transitivity for open sets of the interval) → the published `Devaney.Chaotic Λ F` (sensitivity with n ≥ 0 and > δ; transitivity for open sets of ℝ meeting Λ; Λ ⊆ closure of the periodic points of Λ); reason: equivalent: for ε < δ the time n = 0 is impossible, and > δ versus ≥ ν changes only the constant; since F(Λ) ⊆ Λ, F^k(U ∩ Λ) meets V iff it meets V ∩ Λ
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Theorem 4.6, p. 19 (PDF 21); Appendix A.4 p. 28 (PDF 30)

import Mathlib
import Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete
import Definitions.hex_78.hex_b4.Def_Devaney_chaos

namespace ChaosAutobid

/-- **Theorem 4.6** (arXiv:2602.09118v1, p. 19, PDF 21): the infinite class of instances
`V = [[1, 1/k], [1/k, 1]]`, one for every `k > 1`. For each of them the diagonal is invariant under
(7), with diagonal map `F`, and there are a learning rate `η > 0` and a nonempty compact set
`Λ ⊆ (0, ∞)` with `F(Λ) ⊆ Λ` on which `F` exhibits Devaney chaos (Definition A.4 on `Λ`: sensitive
dependence on initial conditions, topological transitivity and dense periodic points); in
particular `F` is sensitive to initial conditions on `Λ`.

**Formalization Note** The paper calls `Λ` an attractor without defining the term; here `Λ` is a
nonempty compact invariant set (Appendix A.4, p. 28, PDF 30: "a certain set `Λ`" obtained from a
conjugacy with the shift). Devaney chaos is the published `Devaney.Chaotic`. -/
theorem theorem_4_6 (k : ℝ) (hk : 1 < k) :
    ∃ η : ℝ, 0 < η ∧
      (∀ m : ℝ, 0 < m →
        (instanceRicker k hk).toSystem.entropicStep η (fun _ => m) =
          fun _ => rickerDiag k hk η m) ∧
      ∃ Λ : Set ℝ, Λ.Nonempty ∧ IsCompact Λ ∧ Λ ⊆ Set.Ioi 0 ∧
        Set.MapsTo (rickerDiag k hk η) Λ Λ ∧ Devaney.Chaotic Λ (rickerDiag k hk η) := by sorry

end ChaosAutobid
