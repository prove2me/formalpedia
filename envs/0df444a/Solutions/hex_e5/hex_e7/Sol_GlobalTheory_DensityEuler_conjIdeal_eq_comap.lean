-- Prove2me | solution 1 for GlobalTheory.DensityEuler.conjIdeal_eq_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:53:29.626751+00:00
-- url     : https://prove2.me/submissions/6ec7830e-e86f-4508-a81d-6b4866503663

import Mathlib
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_29.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplex
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_69.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramified
import Theorems.hex_2a.hex_6b.Thm_GlobalTheory_DensityEuler_conjInt_coe
import Theorems.hex_74.hex_39.Thm_GlobalTheory_DensityEuler_conjInt_conjInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.DensityEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.DensityEuler
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (P : Ideal (𝓞 E)) :
    Formalism.HermitianLatticesTheory.conjIdeal (K := E) P = P.comap (conjInt hc) := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro r ⟨s, hs, h⟩
    have : r = conjInt hc s := IsFractionRing.injective (𝓞 E) E (h.trans (conjInt_coe hc s).symm)
    rw [SetLike.mem_coe, Ideal.mem_comap, this, conjInt_conjInt]
    exact hs
  · intro r hr
    refine Ideal.subset_span ⟨conjInt hc r, hr, ?_⟩
    rw [conjInt_coe, star_star]
end GlobalTheory.DensityEuler
