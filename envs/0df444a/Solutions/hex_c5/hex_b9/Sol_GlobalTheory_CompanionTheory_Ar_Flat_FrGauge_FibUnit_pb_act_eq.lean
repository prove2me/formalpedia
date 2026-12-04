-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit.pb_act_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:35:54.540503+00:00
-- url     : https://prove2.me/submissions/d15f8c75-561c-4597-a401-9cdf1bd19b3f

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_1b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFns
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Definitions.hex_5e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAppTopEqOfEffectiveEpi
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_d4.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitTrivialOnBothAxes
import Theorems.hex_e2.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_pb_comp
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_pb_id
import Theorems.hex_9d.hex_23.Thm_GlobalTheory_BiextTriv_exists_char
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
theorem _root_.solution {Ch : Type} [AddCommGroup Ch] [Module.Free ℤ Ch] (W : Over S) [IsIntegral W.left]
    (a : splitTorus S Ch ⊗ W ⟶ W) (ha : lift (1 : W ⟶ splitTorus S Ch) (𝟙 W) ≫ a = 𝟙 W)
    (e : splitTorus S Ch ⟶ W) (u : Γ(W.left, ⊤)ˣ)
    (h₁ : pb (lift (𝟙 _) e ≫ a).left u = 1) (h₂ : pb e.left u = 1) :
    pb a.left u = pb (snd (splitTorus S Ch) W).left u := by
  set ρ := pb a.left u * (pb (snd (splitTorus S Ch) W).left u)⁻¹ with hρ
  have hu : pb (GlobalTheory.BiextTriv.unitSec Ch W) ρ = 1 := by
    have c1 : pb (GlobalTheory.BiextTriv.unitSec Ch W) (pb a.left u) = u := by
      rw [← pb_comp, GlobalTheory.BiextTriv.unitSec, ← Over.comp_left, ha, Over.id_left, pb_id]
    have c2 : pb (GlobalTheory.BiextTriv.unitSec Ch W) (pb (snd (splitTorus S Ch) W).left u) = u := by
      rw [← pb_comp, GlobalTheory.BiextTriv.unitSec, ← Over.comp_left, lift_snd, Over.id_left, pb_id]
    rw [hρ, map_mul, map_inv, c1, c2, mul_inv_cancel]
  obtain ⟨χ, hχ⟩ := GlobalTheory.BiextTriv.exists_char (X := Ch) (Y := W) ρ (congrArg Units.val hu)
  have hχ' : ρ = pb (fst (splitTorus S Ch) W).left (charUnit S Ch χ) := Units.ext hχ
  have hc : charUnit S Ch χ = 1 := by
    have c0 : pb (lift (𝟙 _) e).left ρ = charUnit S Ch χ := by
      rw [hχ', ← pb_comp, ← Over.comp_left, lift_fst, Over.id_left, pb_id]
    rw [← c0, hρ, map_mul, map_inv, ← pb_comp, ← pb_comp, ← Over.comp_left, ← Over.comp_left, lift_snd, h₁, h₂]
    simp
  rw [hc, map_one] at hχ'
  exact mul_inv_eq_one.1 (hρ.symm.trans hχ')
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
