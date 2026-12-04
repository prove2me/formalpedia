-- Prove2me | solution 1 for GlobalTheory.ArcQ.FrBC.exists_isoMaps_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:03:48.005267+00:00
-- url     : https://prove2.me/submissions/bcf18868-c8bf-4716-ac4c-0c14c6e842e2

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChange
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsFramedPointOfArcBaseChange
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_ArcQ_FrBC_exists_rigIso_cancel
import Theorems.hex_ff.hex_37.Thm_GlobalTheory_ArcQ_FrBC_gs_of_isoMaps
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrBC
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.ArcQ.FrBC
theorem _root_.solution {S S' S'' : Scheme.{0}} {t : SAB H S} {t' : SAB H S'} {t'' : SAB H S''} {f : S' ⟶ S}
    {g : S'' ⟶ S'} {x : S'' ⟶ S} (m : SABMap t' t f) (m' : SABMap t'' t' g) (n : SABMap t'' t x) (hx : x = g ≫ f)
    (hφ : n.φ = m'.φ ≫ m.φ) {w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)} {w'' : LB.Iso t''.PP.L (t.PP.L.pull n.φ)}
    (hw : RigIso m w) (hw'' : RigIso n w'') {θ : LB.Sec t.PP.L} {θ' : LB.Sec t'.PP.L} {σ : LB.Sec t''.PP.L}
    {s : LB.Sec (t.PP.L.pull m.φ)} {s'' : LB.Sec (t.PP.L.pull n.φ)} (i : IsoMaps w θ' s) (p : PullSec m.φ θ s)
    (i'' : IsoMaps w'' σ s'') (p'' : PullSec n.φ θ s'') :
    ∃ w' : LB.Iso t''.PP.L (t'.PP.L.pull m'.φ), RigIso m' w' ∧ IsoMaps w' σ (thfPull t'.PP.L m'.φ θ') := by
  have he : n.cm.e = m'.cm.e ≫ m.cm.e := by rw [n.base, m'.base, m.base, hx]
  obtain ⟨w', r', tri⟩ := exists_rigIso_cancel m.cm m'.cm n.cm hφ he t''.PP t'.PP t.PP w w'' hw hw''
  refine ⟨w', r', fun (a : PUnit → t'.PP.L.ι) k => fn_ext fun y hy => ?_⟩
  have hi : m'.φ y ∈ t'.PP.L.U (a PUnit.unit) := mem_pull.1 hy.1
  obtain ⟨j, hj⟩ := exists_chart t.PP.isLB (m.φ (m'.φ y))
  have pt : n.φ y = m.φ (m'.φ y) := congrArg (fun q => q y) hφ
  have e1 := gs_of_isoMaps i p (𝟙 _ ≫ m'.φ) y j (a PUnit.unit) hj hi
  have e2 := gs_of_isoMaps i'' p'' (𝟙 _) y j k (pt ▸ hj) hy.2
  have e3 := tri _ (𝟙 _) y j (a PUnit.unit) k hj hi hy.2
  have e4 : (𝟙 _ ≫ m'.φ) ≫ m.φ = 𝟙 _ ≫ n.φ := by rw [Category.assoc, hφ]
  rw [e4, e2, e3, Units.val_mul, _root_.mul_assoc, Units.mul_right_inj] at e1
  refine (gs_res _ y _ hy _).trans ((gs_appLE m'.φ _ _ _ (𝟙 _) y hy.1 _).trans (e1.symm.trans ?_))
  refine Eq.symm ((gs_mul _ y _ hy _ _).trans ?_)
  exact congrArg₂ (· * ·) (gs_unit _ y _ hy _) (gs_res _ y _ hy _)
end GlobalTheory.ArcQ.FrBC
