-- Prove2me | Theorems.hex_39.hex_32.Thm_GlobalTheory_TensorIrr_tenAt_apply
-- name    : GlobalTheory.TensorIrr.tenAt_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:29.782273+00:00
-- url     : https://prove2.me/theorems/3932e5f5-db98-50d4-b205-f630f5e0136b
-- title:
--   Tensor Irr: ten At apply
-- statement:
--   The Tensor Irr construction uses the ten At apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientSpaceStableEqBotOrTop.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientSpaceStableEqBotOrTop.lean#L42-L48

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_89.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientSpaceStableEqBotOrTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorIrr
open Formalism.L2.DIV
variable {K : Type} [Field K] {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.TensorIrr.tenAt_apply (f : ι → MvPolynomial (Fin n × Fin n) K) (τ₀ : ι) (x : MvPolynomial (Fin n × Fin n) K) :
    tenAt f τ₀ x = ten (Function.update f τ₀ x) := by sorry
