-- Prove2me | Theorems.hex_13.hex_87.Thm_StreamDQI_proposition_C_1
-- name    : StreamDQI.proposition_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:08.935145+00:00
-- url     : https://prove2.me/theorems/1387d3b5-12f1-5ad4-9b25-34110e938b3f
-- title:
--   Proposition C.1 (p. 38): rank–nullity interpolation: one nonzero Q vanishing on all high-agreement P
-- statement:
--   Let $a_1,\dots,a_n\in\mathbb F_q$ be distinct, $F_i\subseteq\Sigma$ finite, $N=\sum_i|F_i|$, integers $D,t,K\ge1$, $r\ge0$, $M\ge0$, and $\mathcal Q\subseteq\mathbb F_q[X,Y_0,\dots,Y_r]$ a finite-dimensional subspace with $\deg F_{Q,P}<Dt$ for every $Q\in\mathcal Q$ and every $P$ with $\deg P<K$. Suppose that for each incidence $(a_i,y)$, $y\in F_i$, a system of at most $M$ homogeneous linear conditions on $\mathcal Q$, independent of $P$, guarantees $J_\ell P(a_i)=y\Rightarrow(X-a_i)^D\mid F_{Q,P}(X)$ for $\deg P<K$. If $\dim\mathcal Q>NM$, a nonzero $Q\in\mathcal Q$ satisfies the local conditions at every incidence; and every $Q$ satisfying them has $Q(X,P,P^{(1)},\dots,P^{(r)})\equiv0$ for every $P$ with $\deg P<K$ whose jet hits at least $t$ lists.
--
--   Differences from the source:
--   - generalization: for this Q (the nonzero Q just obtained), every P with deg P < K hitting ≥ t lists has F_{Q,P} ≡ 0 → the vanishing holds for every Q in the common kernel of the local conditions; reason: the argument (≥ t distinct roots of multiplicity D against deg F_{Q,P} < Dt) uses only the local conditions; the nonzero Q of the first clause is one such Q
--   - encoding: a system of at most M homogeneous linear conditions on Q → a finite set cond i y of linear functionals on the subspace with card ≤ M; reason: a homogeneous linear condition on Q is the vanishing of a linear functional
-- source:
--   arXiv:2610.01902v2, Proposition C.1, p. 38

import Mathlib
import Definitions.hex_65.hex_90.Def_StreamDQI_Interpolation

set_option autoImplicit false

open Polynomial

namespace StreamDQI

/-- **Proposition C.1** (adapted from [Jer26, Proposition 3.7]; arXiv:2610.01902v2, p. 38).
Let `a_1, …, a_n ∈ 𝔽_q` be distinct, `F_i ⊆ Σ = 𝔽_q^ℓ` finite, `N = ∑_i |F_i|`, integers
`D, t, K ≥ 1`, `r ≥ 0`, a real `M ≥ 0`, and `Q ⊆ 𝔽_q[X, Y_0, …, Y_r]` a finite-dimensional
subspace with `deg F_{Q,P} < Dt` for every `Q ∈ Q` and every `P` with `deg P < K`. Suppose that
for each incidence `(a_i, y)`, `y ∈ F_i`, a system `cond i y` of at most `M` homogeneous linear
conditions on `Q` (independent of `P`) guarantees `J_ℓ P(a_i) = y ⟹ (X − a_i)^D ∣ F_{Q,P}` for
`deg P < K`. If `dim Q > N M`, then a nonzero `Q ∈ Q` satisfies the local conditions at every
incidence, and every such `Q` satisfies `Q(X, P, P^{(1)}, …, P^{(r)}) ≡ 0` for every `P` with
`deg P < K` whose jet hits at least `t` lists. -/
theorem proposition_C_1 (q ℓ n : ℕ) [Fact q.Prime] (a : Fin n → ZMod q)
    (ha : Function.Injective a) (F : Fin n → Finset (Sym q ℓ)) (D t K r : ℕ) (hD : 1 ≤ D)
    (ht : 1 ≤ t) (hK : 1 ≤ K) (M : ℝ) (hM : 0 ≤ M)
    (Qs : Submodule (ZMod q) (MvPolynomial (IVar r) (ZMod q)))
    [FiniteDimensional (ZMod q) Qs]
    (hdeg : ∀ Q ∈ Qs, ∀ P : (ZMod q)[X], P.degree < K →
      (specialize P Q).degree < ((D * t : ℕ) : WithBot ℕ))
    (cond : Fin n → Sym q ℓ → Finset (Qs →ₗ[ZMod q] ZMod q))
    (hcard : ∀ i, ∀ y ∈ F i, ((cond i y).card : ℝ) ≤ M)
    (hloc : ∀ i, ∀ y ∈ F i, ∀ Q : Qs, (∀ φ ∈ cond i y, φ Q = 0) →
      ∀ P : (ZMod q)[X], P.degree < K → jet ℓ P (a i) = y →
        (X - C (a i)) ^ D ∣ specialize P (Q : MvPolynomial (IVar r) (ZMod q)))
    (hdim : ((∑ i, (F i).card : ℕ) : ℝ) * M < (Module.finrank (ZMod q) Qs : ℝ)) :
    (∃ Q : Qs, Q ≠ 0 ∧ ∀ i, ∀ y ∈ F i, ∀ φ ∈ cond i y, φ Q = 0) ∧
    (∀ Q : Qs, (∀ i, ∀ y ∈ F i, ∀ φ ∈ cond i y, φ Q = 0) →
      ∀ P : (ZMod q)[X], P.degree < K →
        t ≤ (Finset.univ.filter fun i => jet ℓ P (a i) ∈ F i).card →
          specialize P (Q : MvPolynomial (IVar r) (ZMod q)) = 0) := by sorry

end StreamDQI
