-- Prove2me | Theorems.hex_36.hex_9c.Thm_GlobalTheory_ActPolyCoeff_lin_map_eval
-- name    : GlobalTheory.ActPolyCoeff.lin_map_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:40.196483+00:00
-- url     : https://prove2.me/theorems/369c9c49-893a-5d1a-a40c-16efa4067b99
-- title:
--   Act Poly Coeff: lin map eval
-- statement:
--   The Act Poly Coeff construction uses the lin map eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightActionMatrixCoeffPolynomialInEntries.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightActionMatrixCoeffPolynomialInEntries.lean#L36-L43

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightActionMatrixCoeffPolynomialInEntries
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.ActPolyCoeff
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem GlobalTheory.ActPolyCoeff.lin_map_eval {σ V : Type} (x : V → K) (ψ : MvPolynomial σ K →ₗ[K] K) (p : MvPolynomial σ (MvPolynomial V K)) :
    ψ (MvPolynomial.map (MvPolynomial.eval x) p) =
      MvPolynomial.eval x (∑ m ∈ p.support, p.coeff m * MvPolynomial.C (ψ (MvPolynomial.monomial m 1))) := by sorry
