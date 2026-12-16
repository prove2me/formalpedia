-- Prove2me | solution 1 for GlobalTheory.TwU.IntegralHilbert90Unramified.exists_glue_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:58:59.091201+00:00
-- url     : https://prove2.me/submissions/6f1d4f0c-fbba-4173-80b0-903997ce46d4

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_db.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdeleFieldIdentificationEqBaseChangeRingEq
import Definitions.hex_43.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralHilbert90DetHostField
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
import Theorems.hex_16.hex_ea.Thm_GlobalTheory_TwU_IntegralHilbert90Unramified_exists_finiteAdele_of_denom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_3e.hex_4e.Thm_Formalism_UG_P_levelaf_tmul_mem
import Theorems.hex_07.hex_92.Thm_GlobalTheory_AdeleBaseChange_adMap_apply
import Theorems.hex_9a.hex_f9.Thm_GlobalTheory_AdeleBaseChange_coord_tmul
import Theorems.hex_65.hex_69.Thm_GlobalTheory_AdeleBaseChange_exists_coord_denom
import Theorems.hex_0b.hex_23.Thm_GlobalTheory_AdeleBaseChange_locMap_algebraMap
import Theorems.hex_96.hex_a3.Thm_GlobalTheory_TwU_IntegralHilbert90_localComponent_algebraMap
import Theorems.hex_d3.hex_06.Thm_P2M_Formalism_L2_G_Cmp_localComponent_apply__d2a02488885a
import Theorems.hex_26.hex_66.Thm_P2M_GlobalTheory_TwU_IntegralHilbert90_localComponent_apply__1eecdaf6b7c4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.IntegralHilbert90Unramified
open GlobalTheory.AdeleBaseChange GlobalTheory.TwU.IntegralHilbert90
namespace GlobalTheory.TwU.IntegralHilbert90Unramified
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (f : HeightOneSpectrum (𝓞 F) → 𝓞 E) : ∃ a : AfE F E,
    ∀ (g : E →ₐ[F] E) (ι : AfE F E →+* FiniteAdeleRing (𝓞 E) E),
      (∀ x b, ι (x ⊗ₜ[F] b) = algebraMap E _ x * adMap F E b) →
      ∀ P : HeightOneSpectrum (𝓞 E), ι (sigR g _ a) P =
        algebraMap E _ (g (algebraMap (𝓞 E) E (f (P.under (𝓞 F))))) := by
  obtain ⟨D, hD, hc⟩ := exists_coord_denom F E
  have hr : ∀ i, ∃ c : FiniteAdeleRing (𝓞 F) F, ∀ v, c v = algebraMap F (v.adicCompletion F)
      ((Module.finBasis F E).repr (algebraMap (𝓞 E) E (f v)) i) := by
    intro i
    refine exists_finiteAdele_of_denom _ D hD fun v => ?_
    have h1 := hc _ (Formalism.UG.P.levelaf_tmul_mem (f v) (one_mem (intAd F))) i v
    rw [coord_tmul, HeightOneSpectrum.mem_adicCompletionIntegers] at h1
    have e : D • (((Module.finBasis F E).repr (algebraMap (𝓞 E) E (f v))) i • (1 : FiniteAdeleRing (𝓞 F) F)) =
        algebraMap F _ ((D : F) * (Module.finBasis F E).repr (algebraMap (𝓞 E) E (f v)) i) := by
      rw [← Algebra.algebraMap_eq_smul_one, nsmul_eq_mul, ← map_natCast (algebraMap F (FiniteAdeleRing (𝓞 F) F)),
        ← map_mul]
    rw [e] at h1
    exact h1
  choose c hc' using hr
  refine ⟨∑ i, Module.finBasis F E i ⊗ₜ[F] c i, fun g ι hι P => ?_⟩
  have e1 : ι (sigR g (FiniteAdeleRing (𝓞 F) F) (∑ i, Module.finBasis F E i ⊗ₜ[F] c i)) =
      ∑ i, algebraMap E _ (g (Module.finBasis F E i)) * adMap F E (c i) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hι _ _
  rw [e1, ← localComponent_apply₂, map_sum]
  conv_rhs => rw [← (Module.finBasis F E).sum_repr (algebraMap (𝓞 E) E (f (P.under (𝓞 F))))]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, localComponent_algebraMap, localComponent_apply₂, adMap_apply, hc', locMap_algebraMap, Algebra.smul_def, map_mul,
    AlgHom.commutes, map_mul, mul_comm]
end GlobalTheory.TwU.IntegralHilbert90Unramified
