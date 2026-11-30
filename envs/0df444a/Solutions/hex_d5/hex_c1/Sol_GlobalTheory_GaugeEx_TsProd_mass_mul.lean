-- Prove2me | solution 1 for GlobalTheory.GaugeEx.TsProd.mass_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:40.647526+00:00
-- url     : https://prove2.me/submissions/b4e38725-4214-495b-8cfb-de8e76f435b3

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_a3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureBasicPropertiesStatement
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticUnitaryLocalComponents
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSectionStatement
import Definitions.hex_f2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompactsStatement
import Definitions.hex_2e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVectorStatement
import Definitions.hex_cd.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralWittTheoremAlmostAllPlacesStatement
import Definitions.hex_d4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaChangeSetsOutsideFiniteSetStatement
import Definitions.hex_98.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductTailSplitFiniteFactorsStatement
import Definitions.hex_36.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TailProdMulOfLatticeMassMulStatement
import Definitions.hex_1a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralOrthogonalComplementPairIndepGroupElemeStatement
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyIntegralOrthogonalComplementPairStatement
import Definitions.hex_3d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticFormOrbitRationalVectorEqStatement
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalComponentsAdelicUnitaryElementStatement
import Definitions.hex_5f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousUnitaryTwoStepVectorAndTranslatePairStatement
import Definitions.hex_58.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureIsRestrictedProductLocal
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_GaugeEx_TsProd_measurableSet_latV
import Theorems.hex_24.hex_58.Thm_GlobalTheory_GaugeEx_TsProd_measurable_pair
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_GaugeEx_TsProd_exists_sec
import Theorems.hex_b5.hex_ee.Thm_GlobalTheory_GaugeEx_TsProd_fst_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.TsProd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin (M + 1)) (Fin (M + 1)) E} {x : Fin 1 → Fin (M + 1) → E}
  {a : F} {B : Matrix (Fin (M + 1)) (Fin M) E} {J' : Matrix (Fin M) (Fin M) E}
variable {d : ℕ} (b : Module.Basis (Fin d) F E)
namespace GlobalTheory.GaugeEx.TsProd
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {m : Measure (Fin 1 → Fin (M + 1) → Fv F v ⊗[F] E)}
    {m' : Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)} {N : Measure (Fin 2 → Fin (M + 1) → Fv F v ⊗[F] E)}
    (hm : OnOrbit (Fv F v) σ J x m) (hN : TwoStep (Fv F v) σ J x B m m' N)
    (h : ∀ (y : Fin 1 → Fin (M + 1) → Fv F v ⊗[F] E) (g : HA (Fv F v) σ J),
        g • ratTup (F := F) (Fv F v) x = y → y ∈ latV b v →
        m' {y' | pairOf (Fv F v) σ J B y g y' ∈ latV b v} = m' (latV b v)) :
    N (latV b v) = m (latV b v) * m' (latV b v) := by
  obtain ⟨-, s, hs, -⟩ := exists_sec (σ := σ) (J := J) (B := B) (Fv F v) x
  have hL := measurableSet_latV b σ v 2 (M + 1)
  have h1 := hN ((latV b v).indicator 1) (measurable_one.indicator hL) s hs
  rw [lintegral_indicator_one hL] at h1
  rw [h1, mul_comm, ← setLIntegral_const, ← lintegral_indicator (measurableSet_latV b σ v 1 (M + 1))]
  refine lintegral_congr_ae ?_
  have hm' : ∀ᵐ y ∂m, ∃ g : HA (Fv F v) σ J, g • ratTup (F := F) (Fv F v) x = y := hm
  filter_upwards [hm'] with y hy
  have h4 : ∫⁻ y', (latV b v).indicator (1 : (Fin 2 → Fin (M + 1) → Fv F v ⊗[F] E) → ℝ≥0∞) (pairOf (Fv F v) σ J B y (s y) y') ∂m' =
      m' {y' | pairOf (Fv F v) σ J B y (s y) y' ∈ latV b v} := by
    exact lintegral_indicator_one (measurable_pair (B := B) (Fv F v) y (s y) hL)
  rw [h4]
  by_cases hyL : y ∈ latV b v
  · rw [Set.indicator_of_mem hyL, h y (s y) (hs y hy) hyL]
  · rw [Set.indicator_of_notMem hyL]
    have : {y' | pairOf (Fv F v) σ J B y (s y) y' ∈ latV b v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y' hy' => hyL (fst_mem b hy')
    rw [this, measure_empty]
end GlobalTheory.GaugeEx.TsProd
