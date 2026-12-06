-- Prove2me | solution 1 for GlobalTheory.CompHS.Resol.adjEquiv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:47:29.429958+00:00
-- url     : https://prove2.me/submissions/b2982818-39d6-4468-b7cf-fbce0661bc08

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
import Theorems.hex_83.hex_cf.Thm_GlobalTheory_CompHS_Resol_germ_adjEquiv
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_6e.hex_06.Thm_GlobalTheory_Cartier_ext_germ
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_b2.hex_ee.Thm_GlobalTheory_CompHS_Cartier_germ_lift
import Theorems.hex_1f.hex_5b.Thm_GlobalTheory_CompHS_Cartier_isLB_moving
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.ChowHt
open GlobalTheory.Adelic GlobalTheory.HilbertSamuel
open scoped Matrix ComplexOrder
variable {F : Type} [Field F] [NumberField F]
variable {Y : Scheme.{0}} {p : Y ⟶ Sp F} {Λ : Type} [AddCommGroup Λ] {B : Λ → LB Y}
open GlobalTheory.CompHS.Resol
variable {C : Common B} {U : Y.Opens} {D : ℕ} {a₁ a₂ : Λ} {W₁ : Submodule F (H0 p (B a₁) ⊤)}
  {W₂ : Submodule F (H0 p (B a₂) ⊤)} (R : Resol C U D W₁ W₂)
variable {κ : Λ} (ω : H0 R.str (LB.div R.K.bundle (R.pb κ)) R.off)
namespace GlobalTheory.CompHS.Resol
theorem _root_.solution (hω : NowhereZero ω) (h₁ : NoBase (C.isLB a₁) W₁ U) (j : ℕ) {s s' : Λ}
    (h : κ + (a₂ + D • a₁ + j • a₁) = s) (h' : κ + (a₂ + D • a₁ + (j + 1) • a₁) = s') (hs : a₁ + s = s') (w : W₁)
    (m : H0 R.str (R.pb s) R.off) :
    R.adjEquiv ω hω h₁ (j + 1) h' ((R.com.addChart hs).mul (restr le_top (H0.pull R.σ le_top w.1)) m) =
      (oneChart (isLB_tens R.K.isLB (R.com.isLB _)) R.Δ₁.isLB_moving (Nat.cast_succ j).symm).mul
        (restr le_top (R.Δ₁.lift w)) (R.adjEquiv ω hω h₁ j h m) := ext_germ fun z hz => by
  obtain ⟨i, hi⟩ := exists_chart R.K.isLB z
  obtain ⟨k, hk⟩ := R.com.cover z
  obtain ⟨n, hn⟩ := exists_chart R.Δ₁.isLB z
  have hk' (a : Λ) : z ∈ (R.pb a).U (R.com.idx a k) := (R.com.mem a k z).2 hk
  have ha (j : ℕ) : z ∈ (R.adj j).U (R.adjIdx j (i, k, n)) := mem_tw_U.2 ⟨⟨hi, hk' _⟩, hk' _, hn⟩
  refine ⟨R.adjIdx (j + 1) (i, k, n), ha _,
    (mul_cancel_left_mem_nonZeroDivisors (pow_mem (R.Δ₁.reg n z hn) (j + 1))).1 ?_⟩
  have e₁ := R.germ_adjEquiv ω hω h₁ (j + 1) h' ((R.com.addChart hs).mul (restr le_top (H0.pull R.σ le_top w.1)) m)
    (i, k, n) z hz hn (ha _) ⟨hi, hk' _⟩ (hk' _)
  have e₂ := R.germ_adjEquiv ω hω h₁ j h m (i, k, n) z hz hn (ha _) ⟨hi, hk' _⟩ (hk' _)
  have e₃ := (R.com.addChart hs).germ_mul (restr le_top (H0.pull R.σ le_top w.1)) m k z hz (hk' _) (hk' _) (hk' _)
  have e₄ := (oneChart (isLB_tens R.K.isLB (R.com.isLB (a₂ + D • a₁))) R.Δ₁.isLB_moving (Nat.cast_succ j).symm).germ_mul
    (restr le_top (R.Δ₁.lift w)) (R.adjEquiv ω hω h₁ j h m) ((i, R.com.idx _ k), (R.com.idx a₁ k, n)) z hz
    ⟨hk' _, hn⟩ (ha j) (ha (j + 1))
  have e₅ := R.Δ₁.germ_lift w (R.com.idx a₁ k, n) z ⟨hk' _, hn⟩
  replace e₃ := e₃.trans (congrArg (· * _) (germ_restr _ _ _ _ _ _))
  replace e₄ := e₄.trans (congrArg (· * _) (germ_restr _ _ _ _ _ _))
  refine e₁.trans (Eq.trans ?_ (congrArg (_ * ·) e₄).symm)
  refine (congrArg (_ * ·) (e₃.trans (congrArg (· * _) e₅.symm))).trans ?_
  refine (mul_left_comm _ _ _).trans ((congrArg (_ * ·) e₂.symm).trans ?_)
  rw [pow_succ']
  exact mul_mul_mul_comm _ _ _ _
end GlobalTheory.CompHS.Resol
