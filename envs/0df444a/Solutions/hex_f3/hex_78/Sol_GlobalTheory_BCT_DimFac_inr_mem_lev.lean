-- Prove2me | solution 1 for GlobalTheory.BCT.DimFac.inr_mem_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:56:40.587374+00:00
-- url     : https://prove2.me/submissions/1f424c1a-650e-49d3-8948-22a0f8f549b7

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompOfSurjective
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_28.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntegralFixedVectorsEqOneAlmostAllStatement
import Definitions.hex_64.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ISupRangeWeightMapsEqTopDefiniteUnitary
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLevelFixedVectorsDefiniteUnitaryEqProd
import Theorems.hex_aa.hex_a8.Thm_GlobalTheory_BCT_DimFac_mem_lev
import Theorems.hex_77.hex_f2.Thm_GlobalTheory_BCT_DimFac_cInf_inr
import Theorems.hex_01.hex_81.Thm_GlobalTheory_BCT_DimFac_cLoc_inr_eq
import Theorems.hex_f7.hex_b7.Thm_GlobalTheory_BCT_DimFac_cLoc_inr_ne
import Theorems.hex_4c.hex_e8.Thm_GlobalTheory_BCT_DimFac_under_ne
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable {K' : ∀ w : Pl E, Subgroup (UL n w)}
namespace GlobalTheory.BCT.DimFac
theorem _root_.solution (hS : IsSection S) (w : S) (g : UA E n) :
    proj n S (.inr w) g ∈ lev S K' ↔ (⟨cLoc w.1 g, cLoc_mem_UL w.1 g⟩ : UL n w.1) ∈ K' w.1 := by
  rw [mem_lev]
  refine ⟨fun h => ?_, fun h => ⟨cInf_inr w g, fun w' hw' => ?_⟩⟩
  · convert h.2 w.1 w.2 using 1
    exact Subtype.ext (cLoc_inr_eq w g rfl).symm
  · by_cases e : (⟨w', hw'⟩ : S) = w
    · subst e
      convert h using 1
      exact Subtype.ext (cLoc_inr_eq _ g rfl)
    · convert (K' w').one_mem using 1
      exact Subtype.ext (cLoc_inr_ne w g (under_ne hS e))
end GlobalTheory.BCT.DimFac
