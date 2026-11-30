-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.hypIIAt_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:05:11.247212+00:00
-- url     : https://prove2.me/submissions/dfa3158e-e545-406a-b4c0-f026be2cde8b

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Theorems.hex_bc.hex_90.Thm_Formalism_MainNotions_G_Joints_two_mul_localLength_le_maxLength
import Theorems.hex_da.hex_26.Thm_Formalism_MainNotions_G_Joints_thirteen_le
import Theorems.hex_bf.hex_dc.Thm_Formalism_MainNotions_G_Joints_windows_at
import Theorems.hex_33.hex_c5.Thm_Formalism_MainNotions_G_Joints_numII_ev
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_9c.hex_64.Thm_Formalism_MainNotions_AuxBlock8_Pf_Gp_le
import Theorems.hex_22.hex_73.Thm_Formalism_MainNotions_AuxBlock8_Pf_Nv_eq
import Theorems.hex_c8.hex_f9.Thm_Formalism_MainNotions_AuxBlock8_Pf_ev_log
import Theorems.hex_69.hex_cc.Thm_Formalism_MainNotions_AuxBlock8_Pf_ev_pow
import Theorems.hex_09.hex_c6.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_goodReps
import Theorems.hex_b6.hex_27.Thm_Formalism_MainNotions_AuxBlock8_Pf_ord_le_n
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_39.hex_2d.Thm_Formalism_MainNotions_AuxBlock8_Pf_second_level_lt_good_of_log
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (eps ez : ℝ) (hez0 : 0 < ez) (K : Consts) (hK : K.Nonneg) (C31 : ℝ) (h31 : 0 < C31) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D) (X : Inst D L), L.sc.x = x → L.sc.eps = eps → L.sc.ez = ez → Formalism.MainNotions.SizesAt L →
      La K L.sc = L.LaG → rho D K L.sc ≤ L.sc.x ^ (-2 : ℝ) → AuxBlock8.adm1 D L X C31 → HypIIAt D L X K := by
  by_cases he : 0 < eps ∧ eps < 1 / 52
  swap
  · refine Filter.Eventually.of_forall fun x D L _ _ h2 => ?_
    exact absurd ⟨h2 ▸ L.sc.eps_pos, h2 ▸ L.sc.eps_lt⟩ he
  obtain ⟨he0, he1⟩ := he
  have F1 := Pf.ev_pow 7 (-2) 0 (by norm_num)
  have F3 := Pf.ev_log 514 (eps / 8) (by positivity)
  have F4 := Pf.ev_log (3 * Pf.cGE eps) (eps / 8) (by positivity)
  have F5 := Pf.ev_pow 13 0 (ez / 5) (by positivity)
  filter_upwards [F1, F3, F4, F5, numII_ev eps K hK C31 h31, eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop 24] with x f1 f3 f4 f5 hnum hxe hx24 D L X hx heps hez hS hLa hrho h1
  clear F1 F3 F4 F5
  have hnum' := hnum D L hx heps hS
  clear hnum
  subst hx
  subst heps
  subst hez
  intro p hc hp0 t0 ht0
  have hx0 := Pf.sc_x_pos L.sc
  have hx2 : L.sc.x ^ (-2 : ℝ) ≤ 1 / 7 := by
    rw [Real.rpow_zero] at f1; linarith
  have hL2u : L2 D L.sc < goodU L.sc.delta1 := Pf.second_level_lt_good_of_log L hS hxe f3
  have hGp : 3 * (Gp L.sc : ℝ) ≤ L.sc.x ^ (L.sc.eps / 4) := by
    have hG := Pf.Gp_le L.sc hxe
    have hx8 : 0 ≤ L.sc.x ^ (L.sc.eps / 8) := Real.rpow_nonneg hx0.le _
    calc 3 * (Gp L.sc : ℝ) ≤ 3 * (Pf.cGE L.sc.eps * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8)) := by gcongr
      _ = (3 * Pf.cGE L.sc.eps * Real.log L.sc.x) * L.sc.x ^ (L.sc.eps / 8) := by ring
      _ ≤ L.sc.x ^ (L.sc.eps / 8) * L.sc.x ^ (L.sc.eps / 8) := by gcongr
      _ = L.sc.x ^ (L.sc.eps / 4) := by
          rw [← Real.rpow_add hx0]
          congr 1
          ring
  have hord3 : 3 * Gp L.sc ≤ addOrderOf (hP D p) := by
    have := le_trans hGp hc.2.2.2.1
    exact_mod_cast this
  obtain ⟨hr, hg⟩ := Pf.mem_goodReps ht0
  obtain ⟨hNlo, hN40⟩ := (h1 p hc.1 hc.2.2.1 hc.2.2.2.1 hL2u hord3 t0 hr hg).1
  rw [Pf.Nv_eq X p hc.2.2.1 t0 hr] at hNlo hN40
  have hNn' : (topsPos D p t0).card ≤ addOrderOf (hP D p) := by
    have := Finset.card_le_univ (topsPos D p t0)
    rwa [Fintype.card_fin] at this
  have h13 : 13 ≤ ⌊L.sc.x ^ (L.sc.ez / 5)⌋₊ := by
    apply Nat.le_floor
    rw [Real.rpow_zero] at f5
    push_cast
    linarith
  obtain ⟨hw1, hw2⟩ := windows_at L K hK hS hLa (le_trans hrho hx2) hx24 p t0
  have hr2 : 2 ≤ rG L.sc := by
    have : 0 < KG L.sc := by
      unfold KG
      apply Nat.ceil_pos.2
      unfold hG
      positivity
    unfold rG
    omega
  exact ⟨two_mul_localLength_le_maxLength L hS hxe p hc.1 hc.2.2.1, hL2u, hord3, hN40, hw1, hw2, thirteen_le L h13 p hc.1 hc.2.2.1, hr2,
    hnum' p _ _ hc.1 hp0 hc.2.2.2.1 (Pf.ord_le_n D _) hNn' hNlo⟩
end Formalism.MainNotions.G.Joints
