-- Prove2me | Theorems.hex_3d.hex_19.Thm_OAI_Kadison_TracialGNS_stageCoefficient_crossing
-- name    : OAI.Kadison.TracialGNS.stageCoefficient_crossing
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T09:30:57.742997+00:00
-- url     : https://prove2.me/theorems/3d19fbe3-4fdd-412b-9790-f3973309ddf5
-- title:
--   OAI.Kadison.TracialGNS.stageCoefficient_crossing: intermediate lemma from OpenAI, Kadison's similarity theorem through uniform derivation estimates (result family 288)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Kadison.uniform_commutator`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Kadison's similarity theorem through uniform derivation estimates (result family 288)*, OpenAI Math Release, September 23, 2026, result family 288, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0), ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Kadison.TracialGNS`, with `open scoped ComplexOrder InnerProductSpace`, `open Complex ContinuousLinearMap UniformSpace Completion`, `open scoped InnerProductSpace`, `open scoped TensorProduct`, `open scoped TensorProduct InnerProductSpace Topology`, `open UniformSpace Completion Filter`, `open scoped TensorProduct`, `open UniformSpace Completion`, `open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder`, `open PreHilbert`):
--
--   ```lean
--   theorem stageCoefficient_crossing (I : ℕ → Type*)
--       [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] [∀ n, Nonempty (I n)]
--       (φ : ∀ n, Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] A)
--       (e : ∀ {n m : ℕ}, n ≤ m → Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] Matrix (I m) (I m) ℂ)
--       (he : ∀ n m (h : n ≤ m) a, φ m (e h a) = φ n a)
--       (hsize : ∀ n q : ℕ, ∃ m, n ≤ m ∧ q ≤ Fintype.card (I m))
--       (hY : ∀ n (u : unitary (Matrix (I n) (I n) ℂ)),
--         Y.comp (wordConjugation τ hτ (stageUnitary (φ n) u) k).toContinuousLinearMap =
--           (wordConjugation τ hτ (stageUnitary (φ n) u) l).toContinuousLinearMap.comp Y)
--       (hleft : ∀ a : A, Y.comp (wordLeft τ a k) = (wordLeft τ a l).comp Y) :
--       ∃ c : (Fin k ≃ Fin l) → ℂ, ∀ n (a : Matrix (I n) (I n) ℂ)
--         (v : TailSlots k l → Matrix (I n) (I n) ℂ), (∀ j, Matrix.trace (v j) = 0) →
--         stageCoefficient τ Y (φ n) (fun o => o.elim a v) =
--           ((Fintype.card (I n) : ℂ)⁻¹ * Matrix.trace a) *
--             ∑ b : Fin k ≃ Fin l, c b * ∏ i,
--               ((Fintype.card (I n) : ℂ)⁻¹ * Matrix.trace (v (.inl i) * v (.inr (b i))))
--   ```
--
--   **Definitions.** The statement is written with `OAI.Kadison.PreHilbert`, `OAI.Kadison.PreHilbert.power` and `OAI.Kadison.PreHilbert.wordSpace` (definitions bundle `OAIQ039C010` of this split); `OAI.Kadison.TailSlots` (definitions bundle `OAIQ039C014` of this split); `OAI.Kadison.TracialGNS.stageUnitary` (definitions bundle `OAIQ039C018` of this split); `OAI.Kadison.TracialGNS.fullSpace` (definitions bundle `OAIQ039C040` of this split); `OAI.Kadison.TracialGNS.zeroSpace` (definitions bundle `OAIQ039C048` of this split); `OAI.Kadison.TracialGNS.stageCoefficient`, `OAI.Kadison.TracialGNS.wordConjugation` and `OAI.Kadison.TracialGNS.wordLeft` (definitions bundle `OAIQ039C058` of this split).
--
--   **Used by.** The proofs of `OAI_Kadison_TracialGNS_actual_block_classification` and `OAI.Kadison.TracialGNS.stageWord_inner_classification` of this split import it.
-- source:
--   OpenAI, Kadison's similarity theorem through uniform derivation estimates (result family 288), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 288; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf; Apache License 2.0)

import Mathlib
import Definitions.hex_10.hex_92.Def_OAIQ039C058

section

attribute [-instance] _root_.OAI.Kadison.ConcreteCorner.closedCarrier _root_.OAI.Kadison.CyclicColumns.instDecidableEq_solutions _root_.OAI.Kadison.UnitaryDualAction.action _root_.OAI.Kadison.VonNeumannCStar.cstarAlgebra _root_.OAI.Kadison.VonNeumannCStar.isClosed _root_.OAI.Kadison.VonNeumannCStar.smulMemClass _root_.OAI.Kadison.VonNeumannCStar.starOrderedRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion
open scoped InnerProductSpace
open scoped TensorProduct
open scoped TensorProduct InnerProductSpace Topology
open UniformSpace Completion Filter
open scoped TensorProduct
open UniformSpace Completion
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kadison.TracialGNS

open PreHilbert

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) (h1 : τ 1 = 1)

variable {k l : ℕ} (Y : wordSpace (fullSpace τ) (zeroSpace τ) k →L[ℂ]
  wordSpace (fullSpace τ) (zeroSpace τ) l)

include h1 in
theorem stageCoefficient_crossing (I : ℕ → Type*)
    [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] [∀ n, Nonempty (I n)]
    (φ : ∀ n, Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] A)
    (e : ∀ {n m : ℕ}, n ≤ m → Matrix (I n) (I n) ℂ →⋆ₐ[ℂ] Matrix (I m) (I m) ℂ)
    (he : ∀ n m (h : n ≤ m) a, φ m (e h a) = φ n a)
    (hsize : ∀ n q : ℕ, ∃ m, n ≤ m ∧ q ≤ Fintype.card (I m))
    (hY : ∀ n (u : unitary (Matrix (I n) (I n) ℂ)),
      Y.comp (wordConjugation τ hτ (stageUnitary (φ n) u) k).toContinuousLinearMap =
        (wordConjugation τ hτ (stageUnitary (φ n) u) l).toContinuousLinearMap.comp Y)
    (hleft : ∀ a : A, Y.comp (wordLeft τ a k) = (wordLeft τ a l).comp Y) :
    ∃ c : (Fin k ≃ Fin l) → ℂ, ∀ n (a : Matrix (I n) (I n) ℂ)
      (v : TailSlots k l → Matrix (I n) (I n) ℂ), (∀ j, Matrix.trace (v j) = 0) →
      stageCoefficient τ Y (φ n) (fun o => o.elim a v) =
        ((Fintype.card (I n) : ℂ)⁻¹ * Matrix.trace a) *
          ∑ b : Fin k ≃ Fin l, c b * ∏ i,
            ((Fintype.card (I n) : ℂ)⁻¹ * Matrix.trace (v (.inl i) * v (.inr (b i)))) := by
  sorry

end Kadison.TracialGNS
end

end OAI
end
