-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup.intJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:02:34.745613+00:00
-- url     : https://prove2.me/submissions/c80d36d0-2e63-4462-8a2b-3e4ea8cc9d16

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e8.hex_99.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightBoundSetup
import Theorems.hex_d2.hex_00.Thm_PositivityTheory_AdelicQuotientData_HeightBoundSetup_Setup_mset_lt
import Theorems.hex_96.hex_ef.Thm_PositivityTheory_AdelicQuotientData_HeightBoundSetup_Setup_mw
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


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
open PositivityTheory.AdelicQuotientData.HeightBoundSetup
variable {G Γ : Type*} [MeasurableSpace G]
variable {ν : Measure G} {D : G → ℝ} {H : G → ℂ} {T : ℝ → G → G} {r : Γ → G → G} {c C : ℝ}
open PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup
variable (S : Setup ν D H T r c C)
include S
namespace PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup
theorem _root_.solution {z : ℂ} (hz : 0 < z.re) :
    Integrable ({g | D g < 1}.indicator fun g => H g * (D g : ℂ) ^ z) ν := by
  refine Integrable.mono' ((S.int z.re hz).const_mul C) ((S.mw z).indicator (S.mset_lt 1)).aestronglyMeasurable
    (Eventually.of_forall fun g => ?_)
  have hm : 0 ≤ min (D g) (D g)⁻¹ ^ z.re :=
    Real.rpow_nonneg (le_min (S.pos g).le (inv_nonneg.2 (S.pos g).le)) _
  by_cases hg : g ∈ {g | D g < 1}
  · have hg' : D g < 1 := hg
    rw [Set.indicator_of_mem hg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (S.pos g)]
    have : min (D g) (D g)⁻¹ = D g := min_eq_left (hg'.le.trans ((one_le_inv₀ (S.pos g)).2 hg'.le))
    rw [this]
    exact mul_le_mul_of_nonneg_right (S.bdd g) (Real.rpow_nonneg (S.pos g).le _)
  · rw [Set.indicator_of_notMem hg, norm_zero]; exact mul_nonneg S.nonneg hm
end PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup
