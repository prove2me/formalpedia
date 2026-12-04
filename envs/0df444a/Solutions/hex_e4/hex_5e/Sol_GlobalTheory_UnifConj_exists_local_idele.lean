-- Prove2me | solution 1 for GlobalTheory.UnifConj.exists_local_idele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:42.899963+00:00
-- url     : https://prove2.me/submissions/9d963e30-7a08-4ca7-bbf6-68a5cfc2eaef

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c4.hex_e9.Thm_Formalism_UG_P_afsplitI_ne
import Theorems.hex_37.hex_3b.Thm_Formalism_UG_P_afsplitI_self
import Theorems.hex_5d.hex_40.Thm_Formalism_UG_P_afsplit_one_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Ker
open TensorProduct Formalism.UG Formalism.UG.P
noncomputable section
open GlobalTheory GlobalTheory.UnifConj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnifConj
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a : F) (ha : a ≠ 0) :
    ∃ x : (FiniteAdeleRing (𝓞 F) F)ˣ, (x : FiniteAdeleRing (𝓞 F) F) v = algebraMap F _ a ∧
      ∀ w, w ≠ v → (x : FiniteAdeleRing (𝓞 F) F) w = 1 := by
  have hs : ∀ c : F, (1 + afsplitI v (algebraMap F _ c - 1)) v = algebraMap F _ c := fun c => by
    rw [afsplit_add_apply, afsplitI_self, afsplit_one_apply, add_sub_cancel]
  have hn : ∀ (c : F) w, w ≠ v → (1 + afsplitI v (algebraMap F _ c - 1)) w = 1 := fun c w hw => by
    rw [afsplit_add_apply, afsplitI_ne v w hw, afsplit_one_apply, add_zero]
  have hm : (1 + afsplitI v (algebraMap F _ a - 1)) * (1 + afsplitI v (algebraMap F _ a⁻¹ - 1)) = 1 := by
    refine FiniteAdeleRing.ext _ fun w => ?_
    rw [afsplit_mul_apply, afsplit_one_apply]
    by_cases hw : w = v
    · subst hw
      rw [hs, hs, ← map_mul, mul_inv_cancel₀ ha, map_one]
    · rw [hn _ w hw, hn _ w hw, one_mul]
  exact ⟨⟨_, _, hm, by rw [mul_comm, hm]⟩, hs a, hn a⟩
end GlobalTheory.UnifConj
