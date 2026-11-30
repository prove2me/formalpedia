-- Prove2me | solution 1 for GlobalTheory.Ex.Arch.Dict.isPt_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:01:45.123799+00:00
-- url     : https://prove2.me/submissions/a0ac3884-a676-470d-9131-3aa794584c7f

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AnalyticDictionaryIsPointPeriodOrigin
import Theorems.hex_9d.hex_57.Thm_GlobalTheory_Ex_Arch_Dict_analyticDictionary_isPoint_period_origin
import Theorems.hex_ba.hex_27.Thm_GlobalTheory_AnArc_ah_add
import Theorems.hex_88.hex_da.Thm_GlobalTheory_AnArc_e_neg_div
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open scoped BigOperators
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {O : Type} [CommRing O] [StarRing O] {N : NumD ℂ} {B : AnArc O} (d : Dict N B)
namespace GlobalTheory.Ex.Arch
namespace Dict
theorem _root_.solution (v : B.V) : d.IsPt v 1 ↔ ∃ la : B.La, la.y = 0 ∧ v = B.P0 la := by
  constructor
  · rintro ⟨hb, hs⟩
    rw [NumD.Gt.one_b] at hb
    have hl : v.2 ∈ B.abelian₂ := (d.ab.2.2.1 v.2).mp hb.symm
    let l : B.abelian₂ := ⟨v.2, hl⟩
    have hp0 : (1 : ℂ) = B.ah l 0 * d.fr v.2 := by
      have h0 : (d.fr 0 : ℂ) = B.ah l 0 * d.fr (0 + v.2) := d.ab.2.2.2.2.1 l 0
      rwa [zero_add, d.ab.2.2.2.1, Units.val_one] at h0
    have hhalf : ∀ z : ℂ, eTwoPi (z / (2 * Complex.I)) = Complex.exp (Real.pi * z) := by
      intro z
      have := AnArc.e_neg_div (-z)
      rwa [neg_div, neg_neg, mul_neg, neg_neg] at this
    have hint : ∀ x, ∃ m : ℤ, (m : ℂ) = v.1 x + B.H (B.ct x) v.2 / (2 * Complex.I) := by
      intro x
      have hsx := hs x
      rw [NumD.Gt.generator_inv_base, Units.val_one, one_mul] at hsx
      have hp1 : (d.fr (B.ct x) : ℂ) = B.ah l (B.ct x) * d.fr (B.ct x + v.2) := d.ab.2.2.2.2.1 l (B.ct x)
      have hq := B.ah_add l 0 (B.ct x)
      rw [zero_add] at hq
      have hF : (d.fr (B.ct x + v.2) : ℂ) *
          (1 - eTwoPi (v.1 x) * Complex.exp (Real.pi * B.H (B.ct x) v.2)) = 0 := by
        linear_combination hsx + eTwoPi (v.1 x) * d.fr v.2 * hp1 +
          eTwoPi (v.1 x) * d.fr v.2 * d.fr (B.ct x + v.2) * hq -
          eTwoPi (v.1 x) * Complex.exp (Real.pi * B.H (B.ct x) v.2) * d.fr (B.ct x + v.2) * hp0
      have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hF).resolve_left (Units.ne_zero _))
      have he : eTwoPi (v.1 x + B.H (B.ct x) v.2 / (2 * Complex.I)) = 1 := by
        rw [AnArc.e_add, hhalf]
        exact h1.symm
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
      refine ⟨m, ?_⟩
      have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      apply mul_left_cancel₀ hπ
      rw [hm]
      ring
    let n : B.X →+ ℤ :=
      { toFun := fun x => (hint x).choose
        map_zero' := Int.cast_injective (α := ℂ) (by
          rw [(hint 0).choose_spec, Int.cast_zero]
          simp)
        map_add' := fun x y => Int.cast_injective (α := ℂ) (by
          rw [Int.cast_add, (hint (x + y)).choose_spec, (hint x).choose_spec, (hint y).choose_spec]
          simp only [map_add, AnArc.H_add_left]
          ring) }
    refine ⟨AnArc.La.mk 0 n l, AnArc.La.mk_y _ _ _, ?_⟩
    refine Prod.ext (AddMonoidHom.ext fun x => ?_) ?_
    · rw [AnArc.degeneratingTori_basePeriodMap_fst_apply, AnArc.La.mk_y, AnArc.La.mk_n, AnArc.La.mk_l, map_zero,
        AddMonoidHom.zero_apply, zero_add]
      show v.1 x = ((hint x).choose : ℂ) - B.H (B.ct x) v.2 / (2 * Complex.I)
      rw [(hint x).choose_spec]
      ring
    · rw [AnArc.degeneratingTori_basePeriodMap_snd, AnArc.La.mk_y, AnArc.La.mk_l, map_zero, zero_add]
  · rintro ⟨la, hy, rfl⟩
    have h := d.analyticDictionary_isPoint_period_origin la
    rwa [hy, map_zero, NumD.io_zero] at h
end Dict
end GlobalTheory.Ex.Arch
