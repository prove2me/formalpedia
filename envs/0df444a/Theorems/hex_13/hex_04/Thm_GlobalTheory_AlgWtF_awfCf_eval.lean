-- Prove2me | Theorems.hex_13.hex_04.Thm_GlobalTheory_AlgWtF_awfCf_eval
-- name    : GlobalTheory.AlgWtF.awfCf_eval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:12:18.409505+00:00
-- url     : https://prove2.me/theorems/1304a673-29b6-5691-a229-545cf6a3bdaf
-- title:
--   Alg Wt F: awf Cf eval
-- statement:
--   The Alg Wt F construction uses the awf Cf eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgWeightFWeightTensorDualRepOfEmbeddings.lean#L81-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgWeightFWeightTensorDualRepOfEmbeddings.lean#L81-L90

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_da.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgWeightFWeightTensorDualRepOfEmbeddings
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
open GlobalTheory GlobalTheory.AlgWtF
open Formalism.L2.DIV
open scoped Matrix
variable {ι : Type} [Fintype ι] {n : ℕ} {K : Type} [Field K]

theorem GlobalTheory.AlgWtF.awfCf_eval (ℓ : Pol K ι n →ₗ[K] K) (y : ι × Fin n × Fin n → K)
    (Q : MvPolynomial (ι × Fin n × Fin n) (MvPolynomial (ι × Fin n × Fin n) K)) :
    MvPolynomial.eval y (awfCf ℓ Q) = ℓ (MvPolynomial.map (MvPolynomial.eval y) Q) := by sorry
