-- Prove2me | solution 1 for GlobalTheory.BCT.DimFac.proj_proj_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:56:42.157877+00:00
-- url     : https://prove2.me/submissions/663401a1-8829-49fd-8b01-822526804417

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompOfSurjective
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_28.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntegralFixedVectorsEqOneAlmostAllStatement
import Definitions.hex_64.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ISupRangeWeightMapsEqTopDefiniteUnitary
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLevelFixedVectorsDefiniteUnitaryEqProd
import Theorems.hex_6f.hex_a5.Thm_GlobalTheory_BCT_DimFac_ua_ext
import Theorems.hex_ef.hex_46.Thm_GlobalTheory_BCT_DimFac_cInf_inl
import Theorems.hex_e1.hex_40.Thm_GlobalTheory_BCT_DimFac_cLoc_inl
import Theorems.hex_77.hex_f2.Thm_GlobalTheory_BCT_DimFac_cInf_inr
import Theorems.hex_01.hex_81.Thm_GlobalTheory_BCT_DimFac_cLoc_inr_eq
import Theorems.hex_f7.hex_b7.Thm_GlobalTheory_BCT_DimFac_cLoc_inr_ne
import Theorems.hex_4c.hex_e8.Thm_GlobalTheory_BCT_DimFac_under_ne
import Theorems.hex_5f.hex_8b.Thm_GlobalTheory_DefU_gl_ext_evGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.DimFac
open GlobalTheory.DefU GlobalTheory.DefU.LocRet GlobalTheory.BCT.GlobLev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {S : Set (Pl E)}
namespace GlobalTheory.BCT.DimFac
theorem _root_.solution (hS : IsSection S) (i j : InfinitePlace E ⊕ S) (h : i ≠ j) (g : UA E n) :
    proj n S i (proj n S j g) = 1 := by
  rcases i with v | w
  · refine ua_ext ?_ fun u => by rw [cLoc_inl, map_one]
    rw [cInf_inl, map_one]
    rcases j with v' | w'
    · rw [cInf_inl]
      refine gl_ext_evGL fun u => ?_
      rw [map_one]
      by_cases hu : u = v
      · subst hu
        rw [evGL_cutGL_self, evGL_cutGL_of_ne fun e => h (by rw [e])]
      · exact evGL_cutGL_of_ne hu _
    · rw [cInf_inr, map_one]
  · refine ua_ext (by rw [cInf_inr, map_one]) fun u => ?_
    rw [map_one]
    by_cases hu : u.under (𝓞 (maximalRealSubfield E)) = w.1.under (𝓞 (maximalRealSubfield E))
    · rw [cLoc_inr_eq w _ hu]
      rcases j with v' | w'
      · exact cLoc_inl _ _ _
      · exact cLoc_inr_ne w' g (hu ▸ under_ne hS fun e => h (by rw [e]))
    · exact cLoc_inr_ne w _ hu
end GlobalTheory.BCT.DimFac
