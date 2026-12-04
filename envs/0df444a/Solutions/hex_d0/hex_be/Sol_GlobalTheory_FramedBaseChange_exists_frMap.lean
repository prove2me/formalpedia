-- Prove2me | solution 1 for GlobalTheory.FramedBaseChange.exists_frMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:39.482839+00:00
-- url     : https://prove2.me/submissions/1a4663bd-982b-4847-9f93-d9f8d06916d2

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_9f.hex_11.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDVal
import Definitions.hex_95.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBaseChangeEigenBasisStatement
import Definitions.hex_d7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointGeneratorRingBaseChangeStatement
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Theorems.hex_57.hex_c2.Thm_GlobalTheory_FramedBaseChange_spMap_spMap
import Theorems.hex_e7.hex_dc.Thm_GlobalTheory_FramedBaseChange_isTanAt_pull
import Theorems.hex_8e.hex_ee.Thm_GlobalTheory_FramedBaseChange_isEigAt_pull
import Theorems.hex_12.hex_b1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_exists_pullSec
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_5a.hex_82.Thm_GlobalTheory_T_existsUnique_isCombAt_baseChange_of_isEigAt
import Theorems.hex_f7.hex_91.Thm_GlobalTheory_T_framedPoint_generator_ringBaseChange
import Theorems.hex_03.hex_d5.Thm_GlobalTheory_ThetaPtExist_exists_pullSec
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FramedBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.FramedBaseChange
theorem _root_.solution : Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (S T : Type) [CommRing S] [Algebra c.F S] [CommRing T]
    [Algebra c.F T] (ψ : S →ₐ[c.F] T) (y : FrPt Xo c S), ∃ z : FrPt Xo c T, FrMap ψ y z := by
  intro hLaws E _ _ _ H Dw l Xo c S T _ _ _ _ ψ y
  let h : ptO Xo (spMap ψ.toRingHom ≫ y.x) ⟶ ptO Xo y.x := Over.homMk (spMap ψ.toRingHom) rfl
  obtain ⟨s', hs'⟩ := Formalism.MainNotions.ModuliIntegralCharts.H1.GermD.exists_pullSec Xo.univ.t.G Xo.univ.t.PP.L 1 (h ▷ Xo.univ.t.G)
    (whiskerRight_snd _ _) y.s
  refine ⟨
    { x := spMap ψ.toRingHom ≫ y.x
      x_over := by
        rw [Category.assoc, y.x_over]
        unfold sOf
        rw [spMap_spMap, ← RingHom.comp_assoc]
        congr 2
        ext r
        simp
      u := fun τ i => spMap (dualMap ψ.toRingHom) ≫ y.u τ i
      tan := fun τ i => isTanAt_pull ψ.toRingHom (y.tan τ i)
      eig := fun τ i => isEigAt_pull ψ τ (y.eig τ i)
      basis := fun τ w hw he => GlobalTheory.T.existsUnique_isCombAt_baseChange_of_isEigAt E H Dw l Xo c S T ψ y τ w hw he
      s := s'
      gen := GlobalTheory.T.framedPoint_generator_ringBaseChange hLaws E H Dw l Xo c S T ψ.toRingHom y h rfl s' hs' },
    rfl, fun _ _ => rfl, (h ▷ Xo.univ.t.G).left, ?_, ?_, fun i hi => ?_⟩
  · rw [← Over.comp_left, whiskerRight_snd]
  · rw [← Over.comp_left, whiskerRight_fst, Over.comp_left]
    rfl
  · exact (hs' i).symm
end GlobalTheory.FramedBaseChange
