-- Prove2me | solution 1 for GlobalTheory.ArcBaseChange.val_of_isPullTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:47:34.979478+00:00
-- url     : https://prove2.me/submissions/2c4ecba8-6566-4693-b2bf-9baf0a02b5d7

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformiza
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChange
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_85.hex_a7.Thm_P2M_GlobalTheory_ThetaUnit_fam_B_zero_one_22667efa670f
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcBaseChange
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {D : Out.DegPre R} {D' : Out.DegPre R'}
  {B₀ B₀' : Scheme.{0}} {M₀ : LB B₀} {M₀' : LB B₀'} {φ : D.P.A.left ⟶ B₀} {φ' : D'.P.A.left ⟶ B₀'}
  {Φ : D'.P.A.left ⟶ D.P.A.left} {π : B₀' ⟶ B₀} {w : LB.Iso D.P.L (M₀.pull φ)} {wD : LB.Iso D'.P.L (D.P.L.pull Φ)}
  {wp : LB.Iso M₀' (M₀.pull π)} {w' : LB.Iso D'.P.L (M₀'.pull φ')} {th : M₀.Sec} {th' : M₀'.Sec}
namespace GlobalTheory.ArcBaseChange
theorem _root_.solution {t : D.SecB 1 0} (h : ThetaUnit.IsPullTerm D φ w th t) {Z : Scheme.{0}}
    (r : Z ⟶ D.P.A.left) (z : Z) {J} (hJ : Good D.P.L z J) (j₀ : M₀.ι) (hy : φ (r z) ∈ M₀.U j₀) :
    gs (r ≫ φ) z _ (th.f j₀) = (gw w r z j₀ (J r)).val * sval t r z J := by
  have e₁ : r ≫ D.famφB 0 1 = r := by rw [ThetaUnit.famφB_zero_one, Category.comp_id]
  let j : Fin 4 → D.P.L.ι := fun k => J (r ≫ D.famφB 0 k)
  have hj : j 1 = J r := congrArg J e₁
  let V := LB.wchart D.P.L (D.famφB 0) j ⊓ ((M₀.pull φ).U (fun _ => j₀) ⊓ D.P.L.U (j 1))
  have hm : r z ∈ V := ⟨hJ.mem _ r, mem_pull.2 hy, hj ▸ hJ r⟩
  have h₃ : V ≤ φ ⁻¹ᵁ M₀.U j₀ := fun z hz => mem_pull.1 hz.2.1
  have e := congrArg (gs r z V) (h j j₀ V inf_le_left inf_le_right h₃ fun k k' e => congrArg (fun q => J (r ≫ q)) e)
  refine (gs_appLE φ _ _ h₃ r z hm _).symm.trans (e.trans ((gs_mul r z V hm _ _).trans ?_))
  refine (congrArg₂ (· * ·) ((gs_res r z inf_le_right hm _).trans (gs_unit r z _ hm.2 _))
    (gs_res r z inf_le_left hm _)).trans ?_
  rw [← hj]
  rfl
end GlobalTheory.ArcBaseChange
