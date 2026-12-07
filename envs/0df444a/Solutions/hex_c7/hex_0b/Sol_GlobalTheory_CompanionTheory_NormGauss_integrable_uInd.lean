-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormGauss.integrable_uInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:29.732437+00:00
-- url     : https://prove2.me/submissions/86c7bd59-0b38-46ef-8cd4-119589c6f5b1

import Mathlib
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
import Theorems.hex_ae.hex_fe.Thm_GlobalTheory_CompanionTheory_NormGauss_integrable_intInd_mul
import Theorems.hex_3b.hex_b3.Thm_GlobalTheory_CompanionTheory_NormGauss_uInd_eq
import Theorems.hex_fa.hex_32.Thm_GlobalTheory_CompanionTheory_NormGauss_integrable_intInd
import Theorems.hex_25.hex_0c.Thm_GlobalTheory_CompanionTheory_NormGauss_ord_unif


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep Ad3.K.GL2LocalData
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
namespace GlobalTheory.CompanionTheory.NormGauss
theorem _root_.solution : Integrable (uInd : K → ℂ) (haarIntegers K) := by
  have h : (uInd : K → ℂ) = fun x => intInd x - intInd ((unifUnit K : K)⁻¹ * x) :=
    funext (uInd_eq ord_unif)
  rw [h]
  exact integrable_intInd.sub (integrable_intInd_mul (inv_ne_zero (unifUnit K).ne_zero))
end GlobalTheory.CompanionTheory.NormGauss
