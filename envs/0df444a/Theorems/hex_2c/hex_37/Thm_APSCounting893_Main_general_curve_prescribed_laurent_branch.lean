-- Prove2me | Theorems.hex_2c.hex_37.Thm_APSCounting893_Main_general_curve_prescribed_laurent_branch
-- name    : APSCounting893.Main.general_curve_prescribed_laurent_branch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:05:26.089147+00:00
-- url     : https://prove2.me/theorems/2c373b92-5fff-59c0-b443-61db44434cca
-- title:
--   Prescribed Laurent branches of affine curves in arbitrary characteristic
-- statement:
--   Let $K$ be algebraically closed and let $B$ be a finitely generated integral $K$-algebra of Krull dimension one. Let $K[T]\hookrightarrow B$ be an injective parameter map and let $b_0:B\to K$ be a $K$-point with $b_0(T)=0$. Let $M$ be a field containing $B$ and algebraic over its fraction field. Fix the specified extended $t$-adic valuation and residue data on the actual field $E=\overline{K((t))}$.
--
--   There exists an injective field homomorphism
--   $$
--   \rho:M\hookrightarrow E
--   $$
--   fixing $K$, sending the given parameter $T$ to the actual Laurent parameter $t$, and satisfying
--   $$
--   \rho(B)\subseteq\mathcal O_E,\qquad
--   \operatorname{res}(\rho(b))=b_0(b)\quad(b\in B).
--   $$
--
--   This lifts the specified point of an affine curve with its prescribed nonconstant parameter. The coordinate algebra need not be finite over $K[T]$. The statement holds in every characteristic, with no separability or finite-ramification requirement.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 4.2, Lemma 4.4 and Proposition 4.5, printed pp. 17–18, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Supporting complete-base finite-generation step: Stacks Project, Lemma 10.96.12, Tag 031D, https://stacks.math.columbia.edu/tag/031D. This isolates the prescribed-parameter curve-branch lifting argument used for residue coverage.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.general_curve_prescribed_laurent_branch
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (B M : Type) [CommRing B] [IsDomain B] [Field M]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Algebra.FiniteType K B] [Module.IsTorsionFree (Polynomial K) B]
    [Algebra B M] [Algebra K M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M]
    (hdim : ringKrullDim B = 1) (point : B →ₐ[K] K)
    (hPoint : point (algebraMap (Polynomial K) B Polynomial.X) = 0) :
    ∃ ρ : M →+* AlgebraicLaurentField K, Function.Injective ρ ∧
      (∀ c : K, ρ (algebraMap K M c) = LaurentValuationData.constantEmbedding K c) ∧
      ρ (algebraMap B M (algebraMap (Polynomial K) B Polynomial.X)) = D.parameter.val ∧
      ∀ b : B, ∃ w : D.ring, w.val = ρ (algebraMap B M b) ∧ D.residue w = point b := by sorry
