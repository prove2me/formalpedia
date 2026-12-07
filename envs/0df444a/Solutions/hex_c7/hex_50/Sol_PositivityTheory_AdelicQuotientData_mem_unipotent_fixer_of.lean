-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.mem_unipotent_fixer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:42:29.276567+00:00
-- url     : https://prove2.me/submissions/2de721d8-6fdc-4e66-b4e5-af6b90ff1826

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_49.hex_9b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentMeasureProperties
import Theorems.hex_36.hex_c2.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_fx_mul
import Theorems.hex_53.hex_98.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_fx_inv
import Theorems.hex_ee.hex_9d.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_blk_of_mir
import Theorems.hex_91.hex_cc.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_gam_spec
import Theorems.hex_21.hex_56.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_lubinTateSeries_eq_of_coeff_one_eq
import Theorems.hex_da.hex_12.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_exists_coset
import Theorems.hex_96.hex_d0.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_row_mul
import Theorems.hex_c6.hex_85.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_last_row
import Theorems.hex_a1.hex_bd.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_countable_rowT
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
namespace PositivityTheory.AdelicQuotientData
theorem _root_.solution : N0 := by
  intro E _ _ _ k j hj hjk
  have hk : 1 ≤ k := le_trans hj hjk
  refine ⟨fun ξ => UnipotentMeasureProperties.gam_spec hjk ξ, ?_, fun γ γ' h h' => UnipotentMeasureProperties.fx_mul h h', fun γ h => UnipotentMeasureProperties.fx_inv h,
    fun γ γ' h h' => UnipotentMeasureProperties.fx_mul h h', fun γ h => ⟨UnipotentMeasureProperties.fx_inv h, UnipotentMeasureProperties.blk_of_mir hj h⟩, UnipotentMeasureProperties.countable_rowT j, ?_,
    fun γ => ⟨UnipotentMeasureProperties.rowEq γ, UnipotentMeasureProperties.row_mul hk γ⟩, fun ξ g => UnipotentMeasureProperties.last_row hk ξ g⟩
  · intro γ hγ
    obtain ⟨p, hp, hpe⟩ := UnipotentMeasureProperties.exists_coset hj hjk γ hγ
    refine ⟨p, ⟨hp, hpe⟩, ?_⟩
    rintro q ⟨hq, hqe⟩
    obtain ⟨h1, h2⟩ := UnipotentMeasureProperties.lubinTateSeries_eq_of_coeff_one_eq hj hjk hq hp (hqe.symm.trans hpe)
    exact Prod.ext h1 h2
  · intro γ i c hic
    exfalso
    rcases hic with h | h <;> omega
end PositivityTheory.AdelicQuotientData
