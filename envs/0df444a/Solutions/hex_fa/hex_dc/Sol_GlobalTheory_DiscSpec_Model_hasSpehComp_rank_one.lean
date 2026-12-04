-- Prove2me | solution 1 for GlobalTheory.DiscSpec.Model.hasSpehComp_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:02.348565+00:00
-- url     : https://prove2.me/submissions/b94f84d2-6918-460e-adc9-9fadf85e870b

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Theorems.hex_0b.hex_26.Thm_GlobalTheory_DiscSpec_Model_isLocCompGL_iff
import Theorems.hex_23.hex_35.Thm_GlobalTheory_CuspRep_CG_isLoc_ofChar
import Theorems.hex_5d.hex_56.Thm_GlobalTheory_CuspRep_LocUniq_isLocComp_unique
import Theorems.hex_e9.hex_dc.Thm_GlobalTheory_CuspRep_RankOne_exists_eq_twist
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_9d.hex_93.Thm_GlobalTheory_LocGL_isSpeh_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_46.hex_f5.Thm_GlobalTheory_SphGal_spehInf_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host MeasureTheory Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.IdeleCovolume
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.DiscSpec.Model
theorem _root_.solution (π : CuspSub E 1) : HasSpehComp π.V π 1 := by
  obtain ⟨χ, rfl⟩ := RankOne.exists_eq_twist π
  refine ⟨fun w => ⟨_, _, CG.isLoc_ofChar χ w, (isLocCompGL_iff _ _ _).2 (CG.isLoc_ofChar χ w)⟩, fun w σ σ' h h' => ?_,
    fun τ => ⟨_, CG.hasInfChar_ofChar χ τ, by rw [GlobalTheory.SphGal.spehInf_one]; exact CG.hasInfChar_ofChar χ τ⟩⟩
  let _ := GlobalTheory.LocalData.complRel w
  have := GlobalTheory.LocalData.isLocalField w
  obtain ⟨e⟩ := LocUniq.isLocComp_unique _ w σ σ' h ((isLocCompGL_iff _ w σ').1 h')
  obtain ⟨hd, hc⟩ := GlobalTheory.LocGL.isSpeh_one (GlobalTheory.LocGL.IrrGL.of σ.ρ σ.smooth σ.irred)
  exact ⟨hd, hc.of_equiv ((GlobalTheory.LocGL.IrrGL.equivOf σ.ρ σ.smooth σ.irred).symm.trans e) (.refl _)⟩
end GlobalTheory.DiscSpec.Model
