-- Prove2me | solution 1 for GlobalTheory.SW.TensVac.Good.ip_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:43:47.305403+00:00
-- url     : https://prove2.me/submissions/42c824aa-5b76-47cf-bf7a-0049fef07adc

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExOfPow
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndexStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_4e.hex_e5.Thm_GlobalTheory_SW_TensVac_ip_smul_left
import Theorems.hex_60.hex_7b.Thm_GlobalTheory_SW_TensVac_sumEF_swap
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_SW_TensVac_heisG_smul
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_ef.hex_c4.Thm_GlobalTheory_SW_TensVac_rho_ip
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TensVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
variable {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
variable (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (hn : Even n)
include idx hs hn
namespace GlobalTheory.SW.TensVac
namespace Good
theorem _root_.solution (hA : Good X w A) {v : TF n g} (hv : IsVac X bas w A v) {y}
    (hy : y ∉ A) : SW.ip (epsW X w y • heisG X bas y v) v = 0 := by
  have hnot : ¬ ∀ y' ∈ A, ∃ k : ℤ, ∑ i, EF X (y i) (y' i) = k := fun H => hy ((hA.2.1 y).2 H)
  push Not at hnot
  obtain ⟨y', hy', hk⟩ := hnot
  have hvs := hv.1
  have hfix := hv.2.2 y' hy'
  obtain ⟨hHv, -, hc1, -⟩ := laws idx hs hn y hvs
  obtain ⟨-, -, hc2, -⟩ := laws idx hs hn y' hvs
  have hsu : IsSB (epsW X w y • heisG X bas y v) := sb_smul _ hHv
  have hsw := sumEF_swap hs y y'
  set t : ℚ := ∑ i, EF X (y i) (y' i) with ht
  have key : epsW X w y' • heisG X bas y' (epsW X w y • heisG X bas y v) =
      cexp (2 * π * I * t) • (epsW X w y • heisG X bas y v) := by
    have e1 : epsW X w y' • heisG X bas y' (epsW X w y • heisG X bas y v) =
        (epsW X w y' * epsW X w y * cexp (-(π * I * ((∑ k, EF X (y' k) (y k) : ℚ) : ℂ)))) •
          heisG X bas (y' + y) v := by
      rw [heisG_smul, hc2 y, smul_smul, smul_smul]
    have e2 : epsW X w y • heisG X bas y v =
        (epsW X w y * epsW X w y' * cexp (-(π * I * ((∑ k, EF X (y k) (y' k) : ℚ) : ℂ)))) •
          heisG X bas (y + y') v := by
      conv_lhs => rw [← hfix]
      rw [heisG_smul, hc1 y', smul_smul, smul_smul]
    rw [e1, e2, smul_smul, add_comm y' y, hsw]
    congr 1
    have : cexp (-(↑π * I * ((-t : ℚ) : ℂ))) = cexp (2 * π * I * t) * cexp (-(↑π * I * (t : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have hl : cexp (2 * π * I * t) ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    apply hk m
    have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((t : ℚ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2; rw [hm]; ring
    exact_mod_cast this
  have hip := rho_ip idx hs hn (w := w) y' hsu hvs
  rw [key, hfix, ip_smul_left _ hsu hvs] at hip
  have : (cexp (2 * π * I * t) - 1) * SW.ip (epsW X w y • heisG X bas y v) v = 0 := by
    rw [sub_mul, hip, one_mul, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hl
  · exact h
end Good
end GlobalTheory.SW.TensVac
