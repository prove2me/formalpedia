-- Prove2me | solution 1 for GlobalTheory.SW.dbl_zero_and_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:39:39.488736+00:00
-- url     : https://prove2.me/submissions/e8adc3c6-4973-4bf2-9dfa-dba982ca7d37

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FinsumQuotientOfLe
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_a6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TestFunctionWitness
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_42.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergOperatorRationalPointLawsStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_d0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNorm
import Theorems.hex_d0.hex_aa.Thm_GlobalTheory_SW_DblZero_ip_self_pos
import Theorems.hex_55.hex_31.Thm_GlobalTheory_SW_DblZero_ip_add_left
import Theorems.hex_a9.hex_70.Thm_GlobalTheory_SW_DblZero_ip_add_right
import Theorems.hex_31.hex_2e.Thm_GlobalTheory_SW_DblZero_ip_smul
import Theorems.hex_23.hex_1c.Thm_GlobalTheory_SW_DblZero_exists_eq_mul_ip
import Theorems.hex_61.hex_02.Thm_GlobalTheory_SW_DblZero_ip_heisH
import Theorems.hex_f5.hex_2a.Thm_GlobalTheory_SW_DblZero_exists_heisG
import Theorems.hex_f8.hex_98.Thm_P2M_GlobalTheory_SW_DblZero_toCols__dblT_397ef3a76a81
import Theorems.hex_cd.hex_0b.Thm_GlobalTheory_SW_DblZero_dbl_self_ne_zero
import Theorems.hex_7c.hex_e1.Thm_GlobalTheory_SW_WeilAct_ip_smul
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_fd.hex_9f.Thm_GlobalTheory_SW_ind_isSB
import Theorems.hex_8f.hex_e1.Thm_GlobalTheory_SW_ind_ne_zero
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_T_doubledHermitianTestFunction_spec
import Theorems.hex_3a.hex_0f.Thm_GlobalTheory_T_doubledThetaTestFunction_sesquilinear_heisenberg
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory.SW.DblZero
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∃ a : ℂ, a ≠ 0 ∧ ∃ b : ℝ, 0 < b ∧ ∀ φ₁ φ₂ : TF n g, IsSB φ₁ → IsSB φ₂ → dbl X bas idx φ₁ φ₂ 0 = a * ip φ₁ φ₂ ∧ ip (dbl X bas idx φ₁ φ₂) (dbl X bas idx φ₁ φ₂) = b * (ip φ₁ φ₁ * ip φ₂ φ₂) := by
  intro E _ _ _ r X g bas idx n hs hn
  have sb := fun φ ψ h k => (GlobalTheory.T.doubledHermitianTestFunction_spec E r X g bas idx n hs hn φ ψ h k).1
  have lin := GlobalTheory.T.doubledThetaTestFunction_sesquilinear_heisenberg E r X g bas idx n hs hn
  have law := (heisG_laws E r X g bas idx n hs hn).2.2.2
  have add1 := fun φ φ' ψ h h' k => ((lin φ ψ h k).1 φ' h').1
  have add2 := fun φ ψ ψ' h k k' => ((lin φ ψ h k).1 ψ' k').2
  have sm1 : ∀ (a : ℂ) φ ψ, IsSB φ → IsSB ψ →
      dbl X bas idx (a • φ) ψ = a • dbl X bas idx φ ψ (n := n) := fun a φ ψ h k => by
    simpa using (lin φ ψ h k).2.1 a 1
  have sm2 : ∀ (a : ℂ) φ ψ, IsSB φ → IsSB ψ →
      dbl X bas idx φ (a • ψ) = conj a • dbl X bas idx φ ψ (n := n) := fun a φ ψ h k => by
    simpa using (lin φ ψ h k).2.1 1 a
  have hl : ∀ y : Matrix (Fin n) (Fin r) E, ∃ b, ∀ φ ψ, IsSB φ → IsSB ψ →
      dbl X bas idx (heisG X bas y φ) ψ = heisH y b (dbl X bas idx φ ψ) := fun y =>
    ⟨_, fun φ ψ h k => by
      have := (lin φ ψ h k).2.2 y 0
      rwa [(law 0 ψ k).2.1, toCols₁_dblT, sub_zero] at this⟩
  have hr : ∀ y : Matrix (Fin n) (Fin r) E, ∃ d b, ∀ φ ψ, IsSB φ → IsSB ψ →
      dbl X bas idx φ (heisG X bas y ψ) = heisH d b (dbl X bas idx φ ψ) := fun y =>
    ⟨_, _, fun φ ψ h k => by
      have := (lin φ ψ h k).2.2 0 y
      rwa [(law 0 φ h).2.1] at this⟩
  obtain ⟨u, hu, hu0⟩ : ∃ u : TF n g, IsSB u ∧ u ≠ 0 := ⟨_, ind_isSB, ind_ne_zero⟩
  have hd0 := dbl_self_ne_zero idx hs hn hu hu0
  obtain ⟨a, ha⟩ := exists_eq_mul_ip (fun φ ψ : TF n g => dbl X bas idx φ ψ 0)
    (fun _ _ _ h h' k => by simp only [add1 _ _ _ h h' k, Pi.add_apply])
    (fun _ _ _ h k k' => by simp only [add2 _ _ _ h k k', Pi.add_apply])
    (fun a b _ _ h k => by simp only [(lin _ _ h k).2.1 a b, Pi.smul_apply, smul_eq_mul])
    (fun a b φ ψ h k => by
      obtain ⟨y, hy⟩ := exists_heisG hs a b
      simp only [← hy, (lin _ _ h k).2.2 y y, toCols₁_dblT, sub_self, heisH]
      simp [cc])
  have first : ∀ ψ ψ' : TF n g, IsSB ψ → IsSB ψ' → ∃ c : ℂ, ∀ φ φ', IsSB φ → IsSB φ' →
      ip (dbl X bas idx φ ψ) (dbl X bas idx φ' ψ') = c * ip φ φ' := fun ψ ψ' k k' =>
    exists_eq_mul_ip (fun φ φ' : TF n g => ip (dbl X bas idx φ ψ) (dbl X bas idx φ' ψ'))
      (fun _ _ _ h h' l => by
        simp only [add1 _ _ _ h h' k, ip_add_left (sb _ _ h k) (sb _ _ h' k) (sb _ _ l k')])
      (fun _ _ _ h l l' => by
        simp only [add1 _ _ _ l l' k', ip_add_right (sb _ _ h k) (sb _ _ l k') (sb _ _ l' k')])
      (fun a b _ _ h l => by
        simp only [sm1 _ _ _ h k, sm1 _ _ _ l k', ip_smul (sb _ _ h k) (sb _ _ l k')])
      (fun a b φ φ' h l => by
        obtain ⟨y, hy⟩ := exists_heisG hs a b
        obtain ⟨b', hb⟩ := hl y
        simp only [← hy, hb _ _ h k, hb _ _ l k', ip_heisH _ _ (sb _ _ h k) (sb _ _ l k')])
  obtain ⟨c, hc⟩ := exists_eq_mul_ip
    (fun ψ' ψ : TF n g => ip (dbl X bas idx u ψ) (dbl X bas idx u ψ'))
    (fun _ _ _ h h' l => by
      simp only [add2 _ _ _ hu h h', ip_add_right (sb _ _ hu l) (sb _ _ hu h) (sb _ _ hu h')])
    (fun _ _ _ h l l' => by
      simp only [add2 _ _ _ hu l l', ip_add_left (sb _ _ hu l) (sb _ _ hu l') (sb _ _ hu h)])
    (fun a b _ _ h l => by
      simp only [sm2 _ _ _ hu h, sm2 _ _ _ hu l, ip_smul (sb _ _ hu l) (sb _ _ hu h),
        Complex.conj_conj, mul_comm a])
    (fun a b φ φ' h l => by
      obtain ⟨y, hy⟩ := exists_heisG hs a b
      obtain ⟨d, b', hb⟩ := hr y
      simp only [← hy, hb _ _ hu h, hb _ _ hu l, ip_heisH _ _ (sb _ _ hu l) (sb _ _ hu h)])
  obtain ⟨t, ht, et⟩ := ip_self_pos hu hu0
  obtain ⟨s, hs0, es⟩ := ip_self_pos (sb _ _ hu hu) hd0
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨a, fun h0 => hd0 (funext fun d => ?_), s / t ^ 2, by positivity, fun φ ψ h k =>
    ⟨ha _ _ h k, ?_⟩⟩
  · obtain ⟨b, hb⟩ := hl (-d)
    have := ha _ _ (law (-d) u hu).1 hu
    simp only [hb _ _ hu hu, h0, zero_mul, heisH, mul_eq_zero, Complex.exp_ne_zero, or_false,
      zero_sub, neg_neg] at this
    exact this
  · obtain ⟨c', hc'⟩ := first ψ ψ k k
    have e1 := hc' u u hu hu
    have e2 := hc ψ ψ k k
    have e3 := hc u u hu hu
    rw [e2, et] at e1
    rw [es, et] at e3
    rw [hc' _ _ h h]
    push_cast
    rw [e3]
    field_simp
    linear_combination (-ip φ φ) * e1
end GlobalTheory.SW
