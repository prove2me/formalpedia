-- Prove2me | solution 1 for CompanionTheory.Rg.Fl.locPI_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:21:09.497967+00:00
-- url     : https://prove2.me/submissions/a47f7cce-bbfe-44a7-9063-a32da922bd26

import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_75.hex_25.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_AdmissibleOf
import Theorems.hex_8b.hex_1f.Thm_CompanionTheory_Rg_Fl_hasPI_of
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.AutMult
open GlobalTheory.PRep (fixed)
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.Fl
namespace CompanionTheory.Rg.Fl
theorem _root_.solution (h2 : StSimple) (h3 : StStar) (h4 : StHecke) (h5 : StMod) (h7 : StTransfer) (hP : StPair)
    (hU : StCartanU) (hG : StCartanGL) (hM : StMove) (hD : StDict) (hC1 : StDefinite) (hC2 : StSepDef)
    (hC3 : StSepMove) : LocPI := by
  intro F E _ _ _ _ _ σ hc n J hJ v U hUo
  have hcar : HasCartan (GLoc σ J v) := by
    obtain ⟨L, _, _, _, _, h⟩ := hD F E σ hc n J hJ v
    rcases h with ⟨⟨e⟩⟩ | ⟨s, J', a1, a2, a3, a4, a5, ⟨e⟩⟩
    · exact hM _ _ e (hG L n)
    · exact hM _ _ e (hU L s a1 a2 a3 n J' a4 a5)
  obtain ⟨K, hKU, ho, hk, d, l, hcl⟩ := hcar U hUo
  obtain ⟨J', hJ', hpos, ⟨e⟩⟩ := hC1 F E σ hc n J hJ v
  have hco : ((K.map e.toMulEquiv.toMonoidHom : Subgroup _) : Set (GLoc σ J' v)) = e '' K := Subgroup.coe_map _ _
  exact ⟨K, hKU, hasPI_of h2 h3 h4 h5 h7 (hP _ K ho hk) hcl (hC3 _ _ e.toMulEquiv K
    (hC2 F E σ hc n J' hJ' hpos v _ (hco ▸ e.toHomeomorph.isOpenMap _ ho) (hco ▸ hk.image e.continuous)))⟩
end CompanionTheory.Rg.Fl
