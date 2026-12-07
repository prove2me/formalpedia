-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.GenFinLocAH.fixed_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:56:27.504281+00:00
-- url     : https://prove2.me/submissions/e4cc0d13-116a-48ae-9f5c-ff7e13f5651e

import Definitions.hex_de.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocD
import Definitions.hex_67.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocE
import Theorems.hex_64.hex_f2.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_sigI_coe
import Theorems.hex_0e.hex_fd.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_fixed_eq_tmul
import Theorems.hex_28.hex_12.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_mem_of_tmul_mem
import Theorems.hex_b4.hex_fa.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_isUnit_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open scoped TensorProduct
open IsDedekindDomain NumberField GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenFinLocAH
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.Rg.Sw.Glob.GenFinLocAH
theorem _root_.solution (σ : E →ₐ[F] E) (hfix : ∀ x, σ x = x ↔ x ∈ (algebraMap F E).range) (v : HeightOneSpectrum (𝓞 F))
    (z : intLoc F E v) (hz : sigI σ v z = z) : IsUnit z ∨ IsUnit (1 - z) := by
  obtain ⟨a, ha⟩ := fixed_eq_tmul σ hfix v (z : Fv F v ⊗[F] E) (by rw [← sigI_coe]; exact congrArg Subtype.val hz)
  have haO : a ∈ v.adicCompletionIntegers F := mem_of_tmul_mem v a (ha ▸ z.2)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨a, haO⟩ : v.adicCompletionIntegers F) with hu | hu
  · left
    obtain ⟨u, hu⟩ := hu
    have e : z = ⟨((u : v.adicCompletionIntegers F) : Fv F v) ⊗ₜ[F] (1 : E), tmul_one_mem v _ (u : v.adicCompletionIntegers F).2⟩ :=
      Subtype.ext (by rw [ha, hu])
    rw [e]; exact isUnit_tmul v u
  · right
    obtain ⟨u, hu⟩ := hu
    have e : 1 - z = ⟨((u : v.adicCompletionIntegers F) : Fv F v) ⊗ₜ[F] (1 : E), tmul_one_mem v _ (u : v.adicCompletionIntegers F).2⟩ := by
      apply Subtype.ext
      rw [hu]
      show (1 : Fv F v ⊗[F] E) - (z : Fv F v ⊗[F] E) = (1 - a) ⊗ₜ[F] (1 : E)
      rw [ha, TensorProduct.sub_tmul, Algebra.TensorProduct.one_def]
    rw [e]; exact isUnit_tmul v u
end PositivityTheory.Rg.Sw.Glob.GenFinLocAH
