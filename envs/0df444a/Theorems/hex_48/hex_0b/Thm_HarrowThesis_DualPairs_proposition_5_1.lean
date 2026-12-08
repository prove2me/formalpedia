-- Prove2me | Theorems.hex_48.hex_0b.Thm_HarrowThesis_DualPairs_proposition_5_1
-- name    : HarrowThesis.DualPairs.proposition_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:13:21.687198+00:00
-- url     : https://prove2.me/theorems/480b0f0d-6c13-5eed-9b31-a38d28c4d0f5
-- title:
--   Proposition 5.1 — a unitary representation of G × K is multiplicity-free with injective labels iff the two group algebras are double commutants
-- statement:
--   Let $G$ and $K$ be groups and $(\gamma,Y)$ a (complex, finite-dimensional, unitary) representation of $G\times K$ with isotypic decomposition $Y\overset{G\times K}{\cong}\bigoplus_{\mu\in\hat G}\bigoplus_{\nu\in\hat K}U_\mu\otimes V_\nu\otimes\mathbb C^{m_{\mu,\nu}}$ (5.24). Define the algebras $\mathcal A=\gamma(\mathbb C[G\times\{e\}])$ and $\mathcal B=\gamma(\mathbb C[\{e\}\times K])$. The following are equivalent:
--
--   (1) Each $m_{\mu,\nu}$ is either $0$ or $1$, and at most one $m_{\mu,\nu}$ is nonzero for each $\mu$ and each $\nu$ (in other words, $Y\cong\bigoplus_{\lambda\in S}U_{\varphi_G(\lambda)}\otimes V_{\varphi_K(\lambda)}$ with $\varphi_G$, $\varphi_K$ injective).
--
--   (2) $\mathcal B$ is the commutant of $\mathcal A$ in $\mathrm{End}(Y)$, i.e. $\mathcal B=\{x\in\mathrm{End}(Y):[x,a]=0\ \forall a\in\mathcal A\}$, and $\mathcal A$ is the commutant of $\mathcal B$.
--
--   Differences from the source:
--   - reading: the representation space is called $Y$ in (5.24), $W$ in (5.25) and $V$ in condition (2) → one space $Y$ throughout; reason: the proposition concerns the single representation $(\gamma,Y)$ introduced before (5.24); $W$ and $V$ are typos for $Y$.
--   - encoding: $m_{\mu,\nu}$ for $\mu\in\hat G$, $\nu\in\hat K$ and "at most one nonzero for each $\mu$ and each $\nu$" → $m_{\rho,\sigma}=\dim\mathrm{Hom}(U\otimes V,Y)^{G\times K}$ for all unitary irreps $\rho$, $\sigma$ on finite-dimensional inner product spaces, and any two irreps with nonzero multiplicity against the same partner are equivalent; reason: (5.3)–(5.4) identify the multiplicity with this dimension; multiplicities and equivalence are invariant under equivalence, so this is the same as quantifying over $\hat G$, $\hat K$.
--   - encoding: condition (1)'s restatement as the decomposition (5.25) → condition (1) in its multiplicity form only; reason: the thesis introduces (5.25) with "in other words" as the same condition.
--   - encoding: $\mathcal A=\gamma(\mathbb C[G\times\{e\}])$, $\mathcal B=\gamma(\mathbb C[\{e\}\times K])$ → the linear spans of $\{\gamma(g,e)\}$ and $\{\gamma(e,k)\}$ in $\mathrm{End}(Y)$; commutants as `Set.centralizer`; reason: the image of the group algebra is the span of the image of the group (as for $\mathcal A=\mathrm{Span}\{P(s)\}$ on p. 120).
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Proposition 5.1, pp. 123–124

import Mathlib
import Definitions.hex_c5.hex_88.Def_HarrowThesis_DualPairs_RepBasics

namespace HarrowThesis.DualPairs

/-- **Proposition 5.1** (Harrow, arXiv:quant-ph/0512255v1, p. 123–124, after [GW98, §9.2]). Let
`G`, `K` be groups and `(γ, Y)` a finite-dimensional unitary representation of `G × K`. Put
`A = γ(ℂ[G × {e}]) = span{γ(g, e)}` and `B = γ(ℂ[{e} × K]) = span{γ(e, k)}`. The following are
equivalent:
(1) each multiplicity `m_{µ,ν}` of `ρ_µ ⊗ σ_ν` in `Y` is `0` or `1`, and at most one `m_{µ,ν}` is
nonzero for each `µ` and for each `ν`;
(2) `B` is the commutant of `A` in `End(Y)` and `A` is the commutant of `B`. -/
theorem proposition_5_1 {G K : Type*} [Group G] [Group K] {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] (γ : Representation ℂ (G × K) Y)
    (hγ : IsUnitaryRep γ) :
    IsMultiplicityFree γ ↔
      AreDoubleCommutants (Set.range fun g : G => γ (g, 1)) (Set.range fun k : K => γ (1, k)) := by sorry

end HarrowThesis.DualPairs
