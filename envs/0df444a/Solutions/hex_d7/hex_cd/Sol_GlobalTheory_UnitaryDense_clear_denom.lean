-- Prove2me | solution 1 for GlobalTheory.UnitaryDense.clear_denom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:18:49.878554+00:00
-- url     : https://prove2.me/submissions/a4709c3b-a0b6-40e1-891a-4ad75600513e

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CayleyTransformMemRationalUnitaryGroup
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinBasisCoeffsEmbeddingsEvalStatement
import Definitions.hex_aa.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormOneCmFieldDetOneAddNeZeroCharZeroStatement
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZariskiDenseRationalPointsDefiniteUnitaryCharZer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryDense
theorem solution : ∀ {V W K : Type} [Field K] (g : MvPolynomial V K) (f : W → MvPolynomial V K) (P : MvPolynomial W K), ∃ (q : MvPolynomial V K) (k : ℕ), ∀ x : V → K, MvPolynomial.eval x g ≠ 0 → MvPolynomial.eval (fun w => MvPolynomial.eval x (f w) / MvPolynomial.eval x g) P * (MvPolynomial.eval x g) ^ k = MvPolynomial.eval x q := by
  intro V W K _ g f P
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, 0, fun x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨q1, k1, h1⟩ := hp
    obtain ⟨q2, k2, h2⟩ := hq
    refine ⟨q1 * g ^ k2 + q2 * g ^ k1, k1 + k2, fun x hx => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← h1 x hx, ← h2 x hx]
    ring
  | mul_X p w hp =>
    obtain ⟨q1, k1, h1⟩ := hp
    refine ⟨q1 * f w, k1 + 1, fun x hx => ?_⟩
    rw [map_mul, map_mul, ← h1 x hx, MvPolynomial.eval_X]
    field_simp
    ring
