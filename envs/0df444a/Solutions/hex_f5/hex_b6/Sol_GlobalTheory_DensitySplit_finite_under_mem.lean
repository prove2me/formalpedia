-- Prove2me | solution 1 for GlobalTheory.DensitySplit.finite_under_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:41.520485+00:00
-- url     : https://prove2.me/submissions/28fd9347-5536-4d9d-a528-18ef08f3b31d

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.DensitySplit
open Filter Topology Set GroundTheory.Global
namespace GlobalTheory.DensitySplit
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∈ T}.Finite := by
  have : {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∈ T} ⊆
      ⋃ v ∈ (T : Set (HeightOneSpectrum (𝓞 F))),
        {w : HeightOneSpectrum (𝓞 E) | w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E))} := by
    intro w hw
    refine Set.mem_biUnion (x := w.under (𝓞 F)) hw ?_
    show w.asIdeal ∣ _
    rw [Ideal.dvd_iff_le]
    exact Ideal.map_le_iff_le_comap.mpr le_rfl
  refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet fun v _ => ?_) this
  refine Ideal.finite_factors ?_
  exact (Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))).not.mpr v.ne_bot
end GlobalTheory.DensitySplit
