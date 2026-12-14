-- Prove2me | Theorems.hex_25.hex_37.Thm_HaagDuality2D_lemma_A_0_1
-- name    : HaagDuality2D.lemma_A_0_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:18.492209+00:00
-- url     : https://prove2.me/theorems/25373de2-03a7-5d5c-9c5f-3152604439de
-- title:
--   Lemma A.0.1 — Haag duality is stable under removing finitely many sites
-- statement:
--   Let $\pi$ be a representation of the quasi-local algebra $\mathcal A$ on a Hilbert space $\mathcal H$, let $\Gamma\subset\mathbb Z^2$ (in the paper, the lattice points of a cone $\Lambda$) and let $S$ be a finite subset of $\Gamma$. If
--   $$\pi(\mathcal A_{\Gamma\setminus S})''=\pi(\mathcal A_{(\Gamma\setminus S)^c})',$$
--   then $\pi(\mathcal A_\Gamma)''=\pi(\mathcal A_{\Gamma^c})'$.
--
--   Together with Lemma A.0.2 this transfers Haag duality from cone-like regions to regions differing from them by finitely many sites.
--
--   Differences from the source:
--   - generalization: $\Lambda$ a cone → $\Gamma$ any subset of $\mathbb Z^2$; reason: the proof never uses the shape, and the proof of Corollary 4.1.5 applies the lemma to the non-cone region $\tilde\Gamma$ of Eq. (157); specializes to cones
--   - reading: 'a representation of $\mathcal A$' → a unital representation; reason: the proof uses $\pi(\mathcal A_S)\cong M_{d^{|S|}}\otimes1$ (Takesaki IV Prop. 1.8), which requires $\pi(1)=1$
--   - encoding: the quasi-local C*-algebra $\mathcal A_\Gamma$ (norm closure of local algebras), its states and representations → compatible families of local states and of unital $*$-representations of the local algebras; $\pi(\mathcal A_\Gamma)''$ is the bicommutant of $\bigcup_{S\subset\Gamma\text{ finite}}\pi(\mathcal A_S)$; reason: equivalent: states and representations restrict to and extend uniquely from the local algebras, and a bicommutant is unchanged by norm closure
--   - generalization: site dimension $d\ge 2$ → any non-empty finite basis $\iota$ of the site space ($d\ge1$); reason: specializes to $d\ge2$
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 59, Lemma A.0.1

import Mathlib
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal

open scoped ComplexOrder Matrix InnerProductSpace Topology
open Filter

namespace HaagDuality2D

/-- Lemma A.0.1, stated for every region `Γ ⊂ ℤ²` (in the paper `Γ = Λ ∩ ℤ²` for a cone `Λ`):
if `S ⊂ Γ` is finite and `π(A_{Γ \ S})'' = π(A_{(Γ \ S)ᶜ})'`, then `π(A_Γ)'' = π(A_{Γᶜ})'`, for any
(unital) representation `π` of `A`. -/
theorem lemma_A_0_1 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (π : QLRep ι ℋ) (Γ : Set Site) (S : Finset Site) (hS : (S : Set Site) ⊆ Γ)
    (h : vN π (Γ \ S) = commutant π (Γ \ S)ᶜ) :
    vN π Γ = commutant π Γᶜ := by sorry

end HaagDuality2D
