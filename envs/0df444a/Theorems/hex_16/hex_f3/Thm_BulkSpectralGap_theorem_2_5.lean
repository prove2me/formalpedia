-- Prove2me | Theorems.hex_16.hex_f3.Thm_BulkSpectralGap_theorem_2_5
-- name    : BulkSpectralGap.theorem_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:48:02.204768+00:00
-- url     : https://prove2.me/theorems/16f37907-8f30-526a-80bd-cf2f25e13973
-- title:
--   Theorem 2.5 — completeness of the bulk-gap SDP hierarchy
-- statement:
--   Let $(\mathcal A,\tau_F,\delta_F)$ be induced by $F=\{H_{\Lambda(n)}\}_n$ with interaction length $l$, self-adjoint local generators (finitely many per site, generating each site algebra) and uniformly bounded degree $\deg(H)$; let $O$ be a local observable and $\gamma\ge0$.
--
--   1. The state-polynomial relaxation (Definition 2.4) is feasible at every admissible level $(n,d)$ with parameter $\gamma$ if and only if $G_\gamma\neq\emptyset$, i.e. some KMS ground state has a locally non-degenerate bulk gap of at least $\gamma$ in the sense of (S13).
--   2. If $O=O^*$ and $G_\gamma\ne\emptyset$, then $\alpha^{\min}_{n,d}$ is nondecreasing and $\alpha^{\max}_{n,d}$ nonincreasing along admissible levels, and
--   $$\alpha^{\min}_{n,d}\nearrow\langle O\rangle_{\min},\qquad\alpha^{\max}_{n,d}\searrow\langle O\rangle_{\max}\qquad(n,d\to\infty).\tag{S40}$$
--   3. With $O=1$, every $\gamma_{n,d}$ of Eq. (S41) satisfies $\Delta_{\mathrm{bulk}}\le\gamma_{n,d}$, the $\gamma_{n,d}$ are nonincreasing, and
--   $$\gamma_{n,d}\searrow\Delta_{\mathrm{bulk}}\qquad(n,d\to\infty).\tag{S42}$$
--
--   Infeasibility at one finite level therefore certifies an upper bound on the bulk gap, and these certificates converge to $\Delta_{\mathrm{bulk}}$.
--
--   Differences from the source:
--   - generalization: the lattice $\mathbb Z^D$ with $\Lambda(L)=\{-L,\dots,L\}^D$ and $\operatorname{diam}(S)\le l$ in the lattice metric → any site set with an $\mathbb N$-valued pseudometric whose closed balls about a fixed site are the regions $\Lambda(L)$, and $\operatorname{diam}(S)\le l$ in that metric; reason: Remark 2.6: the arguments use only this structure; $\mathbb Z^D$ with the sup-distance is an instance with the same $\Lambda(L)$, and a diameter bound $l$ in the $\ell^1$ lattice metric implies the same bound for the sup-distance
--   - encoding: states $\omega$ of the quasi-local algebra $\mathcal A$; conditions for all $a$ in the domain of $\delta_F$ → consistent families of normalized positive linear functionals on the local algebras $\mathcal A_S$; conditions for all $a\in\mathcal A_{\mathrm{loc}}$; reason: a state of $\mathcal A$ is determined by and extends uniquely from its restriction to $\mathcal A_{\mathrm{loc}}$, and $\mathcal A_{\mathrm{loc}}$ is a core for $\delta_F$ (p. 13)
--   - encoding: $\Delta_{\mathrm{bulk}}=\sup\{\gamma\ge0\mid G_\gamma\ne\emptyset\}$ as a number → a value in $[0,\infty]$; reason: Lean convention; the supremum of an unbounded set is $\infty$ instead of a junk value
--   - reading: the “Furthermore” clause: $\alpha^{\min/\max}_{n,d}$ converge to $\langle O\rangle_{\min/\max}=\min/\max_{\omega\in G_\gamma}\omega(O)$ for a local observable $O$ → stated under the hypotheses $O=O^*$ and $G_\gamma\neq\emptyset$; reason: $\langle O\rangle_{\min/\max}$ are a min/max over $G_\gamma$ (Eq. (S25)) and Definition 2.1 takes $O=O^*$; with $G_\gamma=\emptyset$ they are undefined
--   - reading: levels $(n,d)$ with $n,d$ large enough that $O,H_{\Lambda(n)}\in\mathcal A^{2d}_{\Lambda(n)}$ → admissible levels: additionally $l\le n$ and $\deg(H)\le 2d$; reason: $\Lambda(n-l)$, $2d-\deg(H)$ and $d-\lceil\deg(H)/2\rceil$ in Definition 2.4 are defined only then; all large levels are admissible
--   - encoding: $L^d_n$ on $\mathcal S^{2d}_{\Lambda(n)}$; moment matrices indexed by monomials of degree $\le d$; $\alpha$ as max/min, $\langle O\rangle$ as min/max → $L$ on the whole state-polynomial ring of $\Lambda(n)$; monomials indexed by words of length $\le d$; PSD as nonnegativity of finitely supported Hermitian forms; $\alpha$, $\langle O\rangle$ as sup/inf in $\overline{\mathbb R}$; “converge monotonically” as monotonicity along admissible levels plus convergence along $n,d\to\infty$; reason: the constraints and objective only evaluate $L$ on degree $\le2d$ and every functional there extends; words of length $\le d$ span the same truncation; same values where the extrema are attained
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Theorem 2.5, p. 21 (Definitions 2.1, 2.4, pp. 18-20; proof pp. 21-23)

import Mathlib
import Definitions.hex_ec.hex_40.Def_BulkSpectralGap_Hierarchy

open Filter Topology Matrix

namespace BulkSpectralGap

/-- **Theorem 2.5** (arXiv:2606.03836v5, p. 21; completeness of the hierarchy). Let `D` be a
dynamical system induced by a finite-range interaction with interaction length `l`, with
self-adjoint local generators (finitely many per site, generating each site algebra) and
uniformly bounded degree `deg(H)`; let `O` be a local observable and `γ ≥ 0`.

1. Definition 2.4 is feasible at every admissible level `(n, d)` with parameter `γ` if and only if
   `G_γ ≠ ∅`.
2. If moreover `O = O^*` and `G_γ ≠ ∅`, then `α^min_{n,d}` is nondecreasing and `α^max_{n,d}` is
   nonincreasing along admissible levels, and `α^min_{n,d} → ⟨O⟩_min`, `α^max_{n,d} → ⟨O⟩_max` as
   `n, d → ∞` (Eq. (S40)).
3. With `O = 1`: every `γ_{n,d}` is an upper bound on `Δ_bulk`, `γ_{n,d}` is nonincreasing, and
   `γ_{n,d} → Δ_bulk` (Eq. (S42)). -/
theorem theorem_2_5 {V Q : Type} [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (D : Dyn V Q) (hD : D.IsValid) (gens : GenSet V Q) (hgens : gens.IsValid)
    (hdeg : D.HasUniformDegree gens) (O : LocObs V Q) (γ : ℝ) (hγ : 0 ≤ γ) :
    ((∀ n d, D.IsLevel gens O n d → D.IsFeasibleLevel gens γ n d) ↔ (D.G γ).Nonempty) ∧
    (O.opᴴ = O.op → (D.G γ).Nonempty →
      (∀ n d n' d', D.IsLevel gens O n d → D.IsLevel gens O n' d' → n ≤ n' → d ≤ d' →
        D.alphaMin gens γ O n d ≤ D.alphaMin gens γ O n' d' ∧
          D.alphaMax gens γ O n' d' ≤ D.alphaMax gens γ O n d) ∧
      Tendsto (fun p : ℕ × ℕ => D.alphaMin gens γ O p.1 p.2) atTop (𝓝 (D.expectMin γ O)) ∧
      Tendsto (fun p : ℕ × ℕ => D.alphaMax gens γ O p.1 p.2) atTop (𝓝 (D.expectMax γ O))) ∧
    ((∀ n d, D.IsLevel gens LocObs.one n d → D.bulkGap ≤ D.gammaLevel gens n d) ∧
      (∀ n d n' d', D.IsLevel gens LocObs.one n d → D.IsLevel gens LocObs.one n' d' →
        n ≤ n' → d ≤ d' → D.gammaLevel gens n' d' ≤ D.gammaLevel gens n d) ∧
      Tendsto (fun p : ℕ × ℕ => D.gammaLevel gens p.1 p.2) atTop (𝓝 D.bulkGap)) := by sorry

end BulkSpectralGap
