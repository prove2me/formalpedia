-- Prove2me | Theorems.hex_31.hex_fa.Thm_HaagDuality2D_lemma_2_1_3
-- name    : HaagDuality2D.lemma_2_1_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:56.79858+00:00
-- url     : https://prove2.me/theorems/31faba49-4269-5a1a-8147-2dd63017924f
-- title:
--   Lemma 2.1.3 — the zero-energy projection $P_\Gamma$ lies in $\pi(\mathcal A_\Gamma)''$ and fixes $\Omega$
-- statement:
--   Assume Setting 2.1.2: $\omega_0$ is a pure state of the quantum spin system on $\mathbb Z^2$ with GNS triple $(\mathcal H,\pi,\Omega)$, and $\Phi$ is a uniformly bounded finite-range interaction with $\Phi(X)\ge0$ and $\omega_0(\Phi(X))=0$ for all finite $X$. For $\Gamma\subset\mathbb Z^2$ let
--   $$\mathcal K_\Gamma:=\bigcap_{X\subset\Gamma}\ker\pi(\Phi(X))$$
--   ($X$ finite) and $P_\Gamma$ the orthogonal projection onto $\mathcal K_\Gamma$. Then $P_\Gamma\in\pi(\mathcal A_\Gamma)''$ and $P_\Gamma\Omega=\Omega$.
--
--   The projections $P_\Gamma$, $P_{\Gamma^c}$ are the zero-energy subspaces used in the sufficient condition for Haag duality.
--
--   Differences from the source:
--   - encoding: $P_\Gamma$, the projection onto $\mathcal K_\Gamma$ → the projection onto the closure of $\mathcal K_\Gamma$; reason: $\mathcal K_\Gamma$ is an intersection of kernels of bounded operators, hence closed
--   - encoding: the quasi-local C*-algebra $\mathcal A_\Gamma$ (norm closure of local algebras), its states and representations → compatible families of local states and of unital $*$-representations of the local algebras; $\pi(\mathcal A_\Gamma)''$ is the bicommutant of $\bigcup_{S\subset\Gamma\text{ finite}}\pi(\mathcal A_S)$; reason: equivalent: states and representations restrict to and extend uniquely from the local algebras, and a bicommutant is unchanged by norm closure
--   - generalization: site dimension $d\ge 2$ → any non-empty finite basis $\iota$ of the site space ($d\ge1$); reason: specializes to $d\ge2$
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 6, Lemma 2.1.3

import Mathlib
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal

open scoped ComplexOrder Matrix InnerProductSpace Topology
open Filter

namespace HaagDuality2D

/-- Lemma 2.1.3: in Setting 2.1.2, for every `Γ ⊂ ℤ²` the orthogonal projection `P_Γ` onto
`K_Γ = ⋂_{X ⊂ Γ} ker π(Φ(X))` lies in `π(A_Γ)''` (Eq. (9)) and fixes `Ω` (Eq. (10)). -/
theorem lemma_2_1_3 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (ω₀ : QLState ι) (π : QLRep ι ℋ) (Ω : ℋ) (Φ : Interaction ι)
    (hset : Setting212 ω₀ π Ω Φ) (Γ : Set Site) :
    projP π Φ Γ ∈ vN π Γ ∧ projP π Φ Γ Ω = Ω := by sorry

end HaagDuality2D
