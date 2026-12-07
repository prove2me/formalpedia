-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Factorization.IwasawaDual.iwasawa_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:37.71663+00:00
-- url     : https://prove2.me/submissions/77a3a220-1899-4d10-affb-b4fe4427488e

import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_d0.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylTransposeInvIwasawaReal
import Theorems.hex_12.hex_61.Thm_GlobalTheory_CompanionTheory_GL2Factorization_IwasawaDual_tinvR_mul
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_CompanionTheory_GL2Factorization_IwasawaDual_tinvR_orth
import Theorems.hex_c9.hex_8d.Thm_GlobalTheory_CompanionTheory_GL2Factorization_IwasawaDual_transposeInv_diagonal_real
import Theorems.hex_af.hex_3b.Thm_GlobalTheory_CompanionTheory_GL2Factorization_IwasawaDual_weyl_mul_diagonal_real
import Theorems.hex_45.hex_56.Thm_GlobalTheory_CompanionTheory_GL2Factorization_IwasawaDual_weyl_real_orthogonal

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.IwasawaDual
namespace GlobalTheory.CompanionTheory.GL2Factorization.IwasawaDual
theorem _root_.solution : ∀ (a b : ℝˣ) (k : GL (Fin 2) ℝ), k.val * k.valᵀ = 1 → ∃ k' : GL (Fin 2) ℝ, k'.val * k'.valᵀ = 1 ∧ GL2LocalData.w2R * GL2LocalData.tinvR (dg2 (a * b) b * k) = dg2 (a * (a * b)⁻¹) (a * b)⁻¹ * k' := by
  intro a b k hk
  refine ⟨GL2LocalData.w2R * k, ?_, ?_⟩
  · have : (GL2LocalData.w2R * k).val = GL2LocalData.w2R.val * k.val := rfl
    rw [this, Matrix.transpose_mul, mul_assoc, ← mul_assoc k.val, hk, one_mul, weyl_real_orthogonal]
  · have hab : a * (a * b)⁻¹ = b⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [tinvR_mul, tinvR_orth k hk, transposeInv_diagonal_real, hab, ← mul_assoc, weyl_mul_diagonal_real, mul_assoc]
end GlobalTheory.CompanionTheory.GL2Factorization.IwasawaDual
