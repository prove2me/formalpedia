-- Prove2me | Theorems.hex_39.hex_a3.Thm_NumberField_exists_finset_submodule_of_integer_of_affineProd_le
-- name    : NumberField.exists_finset_submodule_of_integer_of_affineProd_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T07:09:19.791114+00:00
-- url     : https://prove2.me/theorems/39a33de9-2b94-5ee5-b32f-6ad7aa32e0f6
-- title:
--   The affine Subspace Theorem for $S$-integral points
-- statement:
--   Let $F/K$ be an extension of number fields, let $N\ge2$, and fix a finite set $S$ of finite places of $K$, possibly empty. For every infinite place $v$ of $K$ and each $v\in S$, fix an absolute value $w_v$ of $F$ restricting to the given absolute value at $v$. At each of these places fix $N$ independent $F$-linear forms $L_{v,i}$ on $F^N$. For every $\varepsilon>0$ there is a finite family of proper $K$-linear subspaces of $K^N$ such that every nonzero $x\in K^N$ integral outside $S$ satisfying
--
--   $$
--   \prod_{v\mid\infty}\left(\prod_{i=1}^N w_v(L_{v,i}(x))\right)^{m_v}
--   \prod_{v\in S}\prod_{i=1}^N w_v(L_{v,i}(x))\le H_K(x)^{-\varepsilon}
--   $$
--
--   belongs to one of them. Here $m_v$ is the infinite-place multiplicity, $H_K$ is multiplicative height over $K$, and $x$ is mapped to $F^N$ to evaluate the forms. The family is chosen before $x$, and the product inequality includes vectors for which a form vanishes.
-- source:
--   Ralf Stephan, Subspace Theorems, NumberField.exists_finset_submodule_of_integer_of_affineProd_le, https://github.com/rwst/Subspace-Theorems/blob/c98e05fbc89b07c4fca5f45e9a1d0bf7ac97c0ba/DiophantineApproximation/SubspaceAffine.lean (Apache 2.0). Adapted to Lean 4.33.1 with the imported height definitions. Part of the proof of the integer-vector subspace theorem https://prove2.me/theorems/fce873f8-d594-4fb4-8f8a-e6c58c6ee72d.

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data

set_option autoImplicit false

section

open Finset Height IsDedekindDomain Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

variable {ι : Type*} [Fintype ι]

open scoped Classical

theorem exists_finset_submodule_of_integer_of_affineProd_le [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, @AbsoluteValue.LiesOver K F ℝ _ _ _ _ _
      (@EuclideanDomain.toNontrivial F (@Field.toEuclideanDomain F _)) _ (w v.1) v.1)
    (hwFin : ∀ v ∈ S, @AbsoluteValue.LiesOver K F ℝ _ _ _ _ _
      (@EuclideanDomain.toNontrivial F (@Field.toEuclideanDomain F _)) _
      (w (FinitePlace.mk v).1) (FinitePlace.mk v).1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ S, LinearIndependent F (L (FinitePlace.mk v).1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 → (∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
        affineProd S w L x ≤ mulHeight x ^ (-ε) → ∃ W ∈ T, x ∈ W := by sorry

end NumberField

end
