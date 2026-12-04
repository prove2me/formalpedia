-- Prove2me | Theorems.hex_0c.hex_99.Thm_GlobalTheory_ActPolyCoeff_eval_detTwPoly
-- name    : GlobalTheory.ActPolyCoeff.eval_detTwPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:41.197264+00:00
-- url     : https://prove2.me/theorems/0c9978b1-a13a-544d-8229-8eecf0d061ba
-- title:
--   Act Poly Coeff: eval det Tw Poly
-- statement:
--   The Act Poly Coeff construction uses the eval det Tw Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightActionMatrixCoeffPolynomialInEntries.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightActionMatrixCoeffPolynomialInEntries.lean#L85-L91

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightActionMatrixCoeffPolynomialInEntries
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
noncomputable section
open GlobalTheory GlobalTheory.ActPolyCoeff

theorem GlobalTheory.ActPolyCoeff.eval_detTwPoly {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
    (g : ι → GL (Fin n) K) : MvPolynomial.eval (evPt g) (detTwPoly lam) = Formalism.L2.DIV.detTwK lam g := by sorry
