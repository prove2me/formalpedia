-- Prove2me | solution 1 for GlobalTheory.GaugeEx.BasisX.hform_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:19:49.808853+00:00
-- url     : https://prove2.me/submissions/bb3ec4c3-74a7-4078-b92a-03997dc1e0a8

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_de.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasuresTransportUnitarySimilitudeStatement
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaHaarModulusCmFieldElementStatement
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureSmulFactorsEqSmulStatement
import Definitions.hex_30.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActioStatement
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasis
import Theorems.hex_00.hex_12.Thm_GlobalTheory_GaugeEx_BasisX_hform_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.BasisX
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.GaugeEx.BasisX
theorem _root_.solution {A : Type} [CommRing A] (τ : A →+* A) {M : ℕ} (J P : Matrix (Fin M) (Fin M) A)
    (x y : Fin M → A) :
    Formalism.UG.hform τ J (P.mulVec x) (P.mulVec y) = Formalism.UG.hform τ (Formalism.UG.cT τ P * J * P) x y := by
  rw [hform_eq, hform_eq]
  have h : (τ ∘ P.mulVec x) = (P.map τ).mulVec (τ ∘ x) := by
    funext i
    exact RingHom.map_mulVec τ P x i
  rw [h, Formalism.UG.cT, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec (τ ∘ x), Matrix.vecMul_transpose]
end GlobalTheory.GaugeEx.BasisX
