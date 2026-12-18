-- Prove2me | Theorems.hex_39.hex_7d.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_projective_subspace
-- name    : OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:17.645486+00:00
-- url     : https://prove2.me/theorems/397de4d6-0c4c-5566-83e2-fc67e7c2ec2f
-- title:
--   The subspace theorem over a number field with curve-period coefficients at the infinite places and algebraic coefficients at selected finite places
-- statement:
--   "Lean also proves the subspace theorem with coefficients in $F$ at the infinite places and algebraic coefficients at the selected finite places." (Scope, lean/docs/382.md.)
--
--   Let $K$ be a number field, $S$ a finite set of finite places of $K$, and $d$ a finite index type with at least two elements. For each infinite place $v$ let $\sigma_v : K \to \mathbb C$ be a field embedding with $|\sigma_v(x)| = v(x)$; for each $v \in S$ over the rational prime $p$ let $\tau_v : K \to \overline{\mathbb Q_p}$ (`PadicAlgCl p`) be a field embedding with $\|\tau_v(x)\| = |x|_v$ (`finiteAbs`). For each infinite place $v$ let $A_v$ be a $d \times d$ complex matrix with linearly independent rows and all entries in `curvePeriodField`, and for each $v \in S$ let $B_v$ be a $d \times d$ matrix over $\overline{\mathbb Q_p}$ with linearly independent rows and all entries algebraic over $\mathbb Q$. Let $\varepsilon > 0$. Then there is a finite set $U$ of proper $K$-subspaces of $K^d$ such that every nonzero $x \in K^d$ with
--   3499469\prod_{v \mid \infty}\prod_{i}\Big(\tfrac{\|(A_v\,\sigma_v(x))_i\|}{\max_j v(x_j)}\Big)^{\mathrm{mult}(v)/[K:\mathbb Q]} \cdot \prod_{v \in S}\prod_{i}\Big(\tfrac{\|(B_v\,\tau_v(x))_i\|}{\max_j |x_j|_v}\Big)^{\mathrm{localDegree}(v)/[K:\mathbb Q]} \;<\; \exp\big(-(|d|+\varepsilon)\,h(x)\big)3499469
--   lies in some member of $U$, where $h$ is `logHeight`, the absolute logarithmic projective height, and $\sigma_v(x)$ and $\tau_v(x)$ apply the embedding to each coordinate.
--
--   Source: OpenAI's openai/math, result family 382, comparator challenge `lean/ComparatorChallenges/CurvePeriodSubspace.lean` at commit 0a7d702 (Apache License 2.0), the theorem `projective_subspace`, published here verbatim apart from its docstring ("Over a number field, a small normalized product at the infinite places and the finite places in S forces the point into finitely many proper subspaces."). No preprint of the family states this result: the eight preprints that [lean/docs/382.md](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) lists were searched in their LaTeX sources and none contains it, so the quotation above, from that Lean scope description, is the only account of it by OpenAI.
-- source:
--   OpenAI Math Release (December 12, 2026), result family 382, Lean scope description https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md (scope: subspace theorem); comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/CurvePeriodSubspace.lean, Apache License 2.0

import Definitions.hex_12.hex_e0.Def_OAICurvePeriodField
import Definitions.hex_42.hex_8d.Def_OAICurvePeriodHeights
import Mathlib.NumberTheory.Padics.Complex

open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.CurvePeriods

variable {K : Type} [Field K] [NumberField K]

theorem projective_subspace (S : Finset (FinitePrime K)) (d : Type) [Fintype d]
    (hd : 2 ≤ Fintype.card d)
    (σ : InfinitePlace K → K →+* ℂ) (τ : ∀ v : S, K →+* PadicAlgCl (primeBelow v.val).val)
    (hσ : ∀ v x, ‖σ v x‖ = v.val x) (hτ : ∀ v x, ‖τ v x‖ = finiteAbs v.val x)
    (A : InfinitePlace K → Matrix d d ℂ)
    (B : ∀ v : S, Matrix d d (PadicAlgCl (primeBelow v.val).val))
    (ha : ∀ v, LinearIndependent ℂ (A v).row)
    (hb : ∀ v, LinearIndependent (PadicAlgCl (primeBelow v.val).val) (B v).row)
    (hA : ∀ v i j, A v i j ∈ curvePeriodField)
    (hB : ∀ v i j, IsAlgebraic ℚ (B v i j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Finset (Submodule K (d → K)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → K, x ≠ 0 →
        (∏ v : InfinitePlace K, ∏ i, (‖(A v).mulVec (fun j => σ v (x j)) i‖ /
          (⨆ j, v.val (x j))) ^ ((v.mult : ℝ) / Module.finrank ℚ K)) *
        (∏ v : S, ∏ i, (‖(B v).mulVec (fun j => τ v (x j)) i‖ /
          (⨆ j, finiteAbs v.val (x j))) ^ ((localDegree v.val : ℝ) / Module.finrank ℚ K)) <
          Real.exp (-(Fintype.card d + ε) * logHeight x) →
        ∃ W ∈ U, x ∈ W := by
  sorry

end OAI.NumberTheory.Transcendence.CurvePeriods
