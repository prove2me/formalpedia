-- Prove2me | solution 1 for UpperTheory.V.Fb.kfin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:45.016282+00:00
-- url     : https://prove2.me/submissions/46dc364f-99cd-4f18-ac21-f5964db128bb

import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_6c.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MemArchMaxCompactIffOrthogonalAtInfinitePlaces
import Definitions.hex_76.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicHeightInfGLLeOpNorm
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
import Definitions.hex_1a.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsCuspidalOfConstantTermEqZero
import Definitions.hex_bf.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsKFiniteTotallyRealModelOfIsKFinite
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ModerateGrowthTotallyRealModelOfModerateGrowth
import Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
import Theorems.hex_8b.hex_4e.Thm_UpperTheory_V_Fb_infEmb_cptEq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Fb
theorem _root_.solution {φ : TR.Sm E a} (h : IsKFinite φ.1) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => TR.cptRep E a k φ)) := by
  unfold IsKFinite at h
  have hle : (Submodule.span ℂ (Set.range fun k => TR.cptRep E a k φ)).map (TR.Sm E a).subtype ≤ _ :=
    (Submodule.map_span _ _).le.trans (Submodule.span_mono (t := Set.range
      fun k : (Reduction.maxCompact : Subgroup (GA E a)) => rightTranslate (k : GA E a) φ.1) (by
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨⟨infEmb E a (cptEq E a k), (cptEq E a k).2⟩, congrArg (rightTranslate · φ.1) (infEmb_cptEq k)⟩))
  have := Submodule.finiteDimensional_of_le hle
  exact Module.Finite.equiv (Submodule.equivMapOfInjective _ (TR.Sm E a).injective_subtype _).symm
end UpperTheory.V.Fb
