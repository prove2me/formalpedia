-- Prove2me | solution 1 for GlobalTheory.GaugeEx.BasisX.fibAt_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:36:49.264622+00:00
-- url     : https://prove2.me/submissions/bdb829bf-b52c-4dec-b68a-77ffd61bb1b8

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_de.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasuresTransportUnitarySimilitudeStatement
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaHaarModulusCmFieldElementStatement
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureSmulFactorsEqSmulStatement
import Definitions.hex_30.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActioStatement
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasis
import Theorems.hex_8e.hex_8f.Thm_GlobalTheory_GaugeEx_BasisX_qR_mulVec
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_GaugeEx_modu_basic
import Theorems.hex_fb.hex_7b.Thm_GlobalTheory_T_fibreMeasures_transport_unitary_similitude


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
namespace GlobalTheory.GaugeEx.BasisX
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
    (hR : Nice R) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (P : GL (Fin M) E)
    (lam : Measure (R ⊗[F] E)) (ν : Measure R) (β : R) (m : Measure (Fin 1 → Fin M → R ⊗[F] E))
    (hl : lam.IsAddHaarMeasure) (hν : ν.IsAddHaarMeasure)
    (h : FibAt R σ (Formalism.UG.cT (σ : E →+* E) (P : Matrix (Fin M) (Fin M) E) * J *
      (P : Matrix (Fin M) (Fin M) E)) (tupMeas lam 1 M) ν β m) :
    FibAt R σ J (tupMeas lam 1 M) ν β
      (modu (R ⊗[F] E) (inclR R (P : Matrix (Fin M) (Fin M) E).det) •
        m.map (lrAct ((P : Matrix (Fin M) (Fin M) E).map (inclR R)) 1)) := by
  have hdet : ((P : Matrix (Fin M) (Fin M) E).map (inclR (F := F) R)).det =
      inclR R (P : Matrix (Fin M) (Fin M) E).det := (RingHom.map_det _ _).symm
  have hu : IsUnit ((P : Matrix (Fin M) (Fin M) E).map (inclR (F := F) R)).det := by
    rw [hdet]
    exact ((Matrix.isUnits_det_units P)).map _
  have := GlobalTheory.T.fibreMeasures_transport_unitary_similitude F E σ R hR M _ J lam ν β 1 m _ hl hν hu isUnit_one
    (fun z => by rw [one_mul, qR_mulVec]) h
  rw [one_mul, (modu_basic R).2.2.1, inv_one, mul_one, hdet] at this
  exact this
end GlobalTheory.GaugeEx.BasisX
