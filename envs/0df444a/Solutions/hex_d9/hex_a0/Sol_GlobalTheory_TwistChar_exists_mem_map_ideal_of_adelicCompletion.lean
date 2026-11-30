-- Prove2me | solution 1 for GlobalTheory.TwistChar.exists_mem_map_ideal_of_adelicCompletion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:53:34.182836+00:00
-- url     : https://prove2.me/submissions/86e7c5fa-66d2-4e08-9d4f-0c72e495aac9

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistChar
open GlobalTheory.AdLat GlobalTheory.AdLat.RootNear
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.TwistChar
theorem _root_.solution (I : Ideal (𝓞 E)) (z : RA F E)
    (hz : z ∈ hat1 F ((algebraMap (𝓞 E) E) '' (I : Set (𝓞 E)))) :
    ∃ s ∈ I.map (ratHat F E), (s : RA F E) = z := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, _, ⟨s, hs, rfl⟩, rfl⟩ := hx
    refine ⟨⟨_, tmul_mem F E a ha 1⟩ * ratHat F E s, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hs), ?_⟩
    change (a ⊗ₜ[F] (algebraMap (𝓞 E) E 1)) * ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (algebraMap (𝓞 E) E s)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_one, one_mul]
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨s, hs, rfl⟩ := h1
    obtain ⟨t, ht, rfl⟩ := h2
    exact ⟨s + t, add_mem hs ht, rfl⟩
  | neg x _ h =>
    obtain ⟨s, hs, rfl⟩ := h
    exact ⟨-s, neg_mem hs, rfl⟩
end GlobalTheory.TwistChar
