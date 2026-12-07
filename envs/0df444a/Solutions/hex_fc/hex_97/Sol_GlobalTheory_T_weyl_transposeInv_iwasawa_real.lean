-- Prove2me | solution 1 for GlobalTheory.T.weyl_transposeInv_iwasawa_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:53.494481+00:00
-- url     : https://prove2.me/submissions/eb458eb1-1af2-4138-8006-91191cd71d3a

import Mathlib
import Definitions.hex_d0.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylTransposeInvIwasawaReal
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a7.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylTransposeInvIwasawaRealStatement
import Theorems.hex_c5.hex_0c.Thm_GlobalTheory_CompanionTheory_GL2Factorization_IwasawaDual_iwasawa_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (a b : ℝˣ) (k : GL (Fin 2) ℝ), k.val * k.valᵀ = 1 → ∃ k' : GL (Fin 2) ℝ, k'.val * k'.valᵀ = 1 ∧ GL2LocalData.w2R * GL2LocalData.tinvR (dg2 (a * b) b * k) = dg2 (a * (a * b)⁻¹) (a * b)⁻¹ * k' := by
  first | exact @GlobalTheory.CompanionTheory.GL2Factorization.IwasawaDual.iwasawa_dual | exact GlobalTheory.CompanionTheory.GL2Factorization.IwasawaDual.iwasawa_dual | (intros; apply GlobalTheory.CompanionTheory.GL2Factorization.IwasawaDual.iwasawa_dual <;> assumption)
end _root_.GlobalTheory.T
