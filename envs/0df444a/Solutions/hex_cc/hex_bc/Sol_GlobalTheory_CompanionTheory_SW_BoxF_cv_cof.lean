-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BoxF.cv_cof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:24:54.912426+00:00
-- url     : https://prove2.me/submissions/104d201b-c40e-4979-b2ec-20394667261f

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_af.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleLocalGlobalProperties
import Definitions.hex_ef.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficient
import Definitions.hex_fe.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealContinuousEmbeddingInfiniteAdeles
import Definitions.hex_36.hex_c6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust
import Theorems.hex_33.hex_3e.Thm_GlobalTheory_CompanionTheory_SW_BoxF_mem_lat_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BoxF
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {n M : ℕ}
namespace GlobalTheory.CompanionTheory.SW.BoxF
theorem _root_.solution (N : ℕ) (hN : 0 < N) :
    ∀ᶠ v in Filter.cofinite, ∀ Y : Fin n → Fin M → Fv F v ⊗[F] E,
      (fun a i => (N : Fv F v ⊗[F] E) * Y a i) ∈ latV b v → Y ∈ latV b v := by
  have h := (algebraMap F (Af F) ((N : F)⁻¹)).2
  filter_upwards [h] with v hv Y hY a i k
  have h1 := (mem_lat_iff b N v Y).1 hY a i k
  have hN0 : (N : Fv F v) ≠ 0 := by
    have h0 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [← map_natCast (algebraMap F (Fv F v)) N]
    exact (map_ne_zero (algebraMap F (Fv F v))).2 h0
  have h2 : (N : Fv F v)⁻¹ ∈ v.adicCompletionIntegers F := by
    have e : evalV F v (algebraMap F (Af F) ((N : F)⁻¹)) = (N : Fv F v)⁻¹ := by
      rw [AlgHom.commutes, map_inv₀, map_natCast]
    rw [← e]
    exact hv
  have h3 := mul_mem h2 h1
  rwa [← mul_assoc, inv_mul_cancel₀ hN0, one_mul] at h3
end GlobalTheory.CompanionTheory.SW.BoxF
