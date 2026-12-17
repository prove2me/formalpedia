-- Prove2me | Theorems.hex_02.hex_f8.Thm_RealTsirelson_lemma_16
-- name    : RealTsirelson.lemma_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:53.93406+00:00
-- url     : https://prove2.me/theorems/02f8cf68-73e1-5c33-a172-c06fb37bc636
-- title:
--   Lemma 16 — $\Gamma$ restricts to a real $*$-algebra isomorphism $\mathfrak A^G_{\mathbb C}\to\mathfrak A^{G,J}_{\mathbb R}$
-- statement:
--   **Lemma 16.** Let $U$ be a unitary representation of a group $G$ on $\mathbb C^d$. The realification $\Gamma$ maps the complex fixed-point algebra $\mathfrak A^G_{\mathbb C}=\{X:U(g)XU(g)^\dagger=X\ \forall g\}$ bijectively onto the real fixed-point algebra $\mathfrak A^{G,J}_{\mathbb R}=\{Y\in M_{2d}(\mathbb R):O(g)YO(g)^T=Y\ \forall g,\ J_dYJ_d^T=Y\}$, $O(g)=\Gamma(U(g))$, and $\Gamma$ is a real $*$-algebra homomorphism: $\Gamma(X+Y)=\Gamma(X)+\Gamma(Y)$, $\Gamma(cX)=c\,\Gamma(X)$ for real $c$, $\Gamma(XY)=\Gamma(X)\Gamma(Y)$, $\Gamma(1_d)=1_{2d}$ and $\Gamma(X^\dagger)=\Gamma(X)^T$ (adjoint on the source, transpose on the target).
--
--   Differences from the source:
--   - generalization: $G$ a Lie or finite group (p. 24) → $G$ an arbitrary group with a unitary representation; reason: the statement uses only the group law and the representation; a Lie or finite group is a group
--   - encoding: "bijective real $*$-algebra isomorphism" $\mathfrak A^G_{\mathbb C}\to\mathfrak A^{G,J}_{\mathbb R}$ → `Set.BijOn Γ` between the two sets together with the real $*$-algebra identities of $\Gamma$ on all of $M_d(\mathbb C)$; reason: the identities on all matrices restrict to the subalgebra; with the bijection they say that the restriction is a real $*$-algebra isomorphism
-- source:
--   arXiv:2610.06767v1, Lemma 16, p. 28

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_00.hex_e4.Def_RealTsirelson_InvariantQT

open scoped Kronecker Matrix

namespace RealTsirelson

/-- **Lemma 16** (arXiv:2610.06767v1, p. 28). For a unitary representation `U` of a group `G`,
the realification `Γ` restricts to a bijection from the complex fixed-point algebra `𝔄^G_ℂ` onto
the real fixed-point algebra `𝔄^{G,J}_ℝ`, and it is a real `∗`-algebra homomorphism: additive,
real-homogeneous, multiplicative, unital, and `Γ(X†) = Γ(X)ᵀ` (adjoint on the source, transpose on
the target). -/
theorem lemma_16 {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) :
    Set.BijOn RealQT.stdMap (fixedC U) (fixedR U) ∧
      (∀ X Y : Matrix ι ι ℂ, RealQT.stdMap (X + Y) = RealQT.stdMap X + RealQT.stdMap Y) ∧
      (∀ (c : ℝ) (X : Matrix ι ι ℂ), RealQT.stdMap ((c : ℂ) • X) = c • RealQT.stdMap X) ∧
      (∀ X Y : Matrix ι ι ℂ, RealQT.stdMap (X * Y) = RealQT.stdMap X * RealQT.stdMap Y) ∧
      RealQT.stdMap (1 : Matrix ι ι ℂ) = 1 ∧
      ∀ X : Matrix ι ι ℂ, RealQT.stdMap Xᴴ = (RealQT.stdMap X)ᵀ := by sorry

end RealTsirelson
