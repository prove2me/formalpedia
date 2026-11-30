-- Prove2me | solution 1 for GlobalTheory.SW.TensVac.Good.proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:57:15.54268+00:00
-- url     : https://prove2.me/submissions/a3d7fb77-a081-43d8-b519-aa6f8fad160a

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExOfPow
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndexStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_69.hex_ee.Thm_GlobalTheory_SW_TensVac_sum_sb_ip
import Theorems.hex_58.hex_74.Thm_GlobalTheory_SW_TensVac_heisG_sum
import Theorems.hex_df.hex_ac.Thm_GlobalTheory_SW_TensVac_Good_uniq
import Theorems.hex_b9.hex_66.Thm_GlobalTheory_SW_TensVac_rho_sb
import Theorems.hex_71.hex_25.Thm_GlobalTheory_SW_TensVac_rho_zero
import Theorems.hex_ef.hex_c4.Thm_GlobalTheory_SW_TensVac_rho_ip
import Theorems.hex_c2.hex_5b.Thm_GlobalTheory_SW_TensVac_Good_rho_rho
import Theorems.hex_c6.hex_40.Thm_GlobalTheory_SW_TensVac_Good_finite
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution (hA : Good X w A) {φ v : TF n g} (hφ : IsSB φ) (hv : IsVac X bas w A v) :
    IsSB (projA X bas w A φ) ∧ projA X bas w A φ = SW.ip φ v • v := by
  set O := (fun y => epsW X w y • heisG X bas y φ) '' (A : Set (Matrix (Fin n) (Fin r) E)) with hO
  have hfin : O.Finite := Good.finite idx hs hn hA hφ
  have hmemO : ∀ ψ ∈ hfin.toFinset, IsSB ψ := by
    intro ψ hψ
    rw [Set.Finite.mem_toFinset] at hψ
    obtain ⟨y, -, rfl⟩ := hψ
    exact rho_sb idx hs hn y hφ
  obtain ⟨hsum, hip⟩ := sum_sb_ip hfin.toFinset hmemO hv.1
  have hipφ : ∀ ψ ∈ hfin.toFinset, SW.ip ψ v = SW.ip φ v := by
    intro ψ hψ
    rw [Set.Finite.mem_toFinset] at hψ
    obtain ⟨y, hy, rfl⟩ := hψ
    conv_lhs => rw [← hv.2.2 y hy]
    exact rho_ip idx hs hn y hφ hv.1
  rw [Finset.sum_congr rfl hipφ, Finset.sum_const, nsmul_eq_mul] at hip
  have hfix : ∀ z ∈ A, epsW X w z • heisG X bas z (∑ ψ ∈ hfin.toFinset, ψ) = ∑ ψ ∈ hfin.toFinset, ψ := by
    intro z hz
    rw [heisG_sum, Finset.smul_sum]
    refine Finset.sum_nbij' (fun ψ => epsW X w z • heisG X bas z ψ)
      (fun ψ => epsW X w (-z) • heisG X bas (-z) ψ) ?_ ?_ ?_ ?_ ?_
    · intro ψ hψ
      simp only [Set.Finite.mem_toFinset] at hψ ⊢
      obtain ⟨y, hy, rfl⟩ := hψ
      exact ⟨z + y, add_mem hz hy, (Good.rho_rho idx hs hn hA hz hy hφ).symm⟩
    · intro ψ hψ
      simp only [Set.Finite.mem_toFinset] at hψ ⊢
      obtain ⟨y, hy, rfl⟩ := hψ
      exact ⟨-z + y, add_mem (neg_mem hz) hy, (Good.rho_rho idx hs hn hA (neg_mem hz) hy hφ).symm⟩
    · intro ψ hψ
      have h1 := hmemO ψ hψ
      rw [Good.rho_rho idx hs hn hA (neg_mem hz) hz h1, neg_add_cancel, rho_zero idx hs hn h1]
    · intro ψ hψ
      have h1 := hmemO ψ hψ
      rw [Good.rho_rho idx hs hn hA hz (neg_mem hz) h1, add_neg_cancel, rho_zero idx hs hn h1]
    · intro ψ hψ; rfl
  have hU := Good.uniq hs hA hv hsum hfix
  have hcard : (hfin.toFinset.card : ℂ) ≠ 0 := by
    have h0 : φ ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]; exact ⟨0, zero_mem A, rho_zero idx hs hn hφ⟩
    exact_mod_cast (Finset.card_pos.2 ⟨φ, h0⟩).ne'
  have hproj : projA X bas w A φ = ((hfin.toFinset.card : ℂ))⁻¹ • ∑ ψ ∈ hfin.toFinset, ψ := by
    rw [projA, finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card O hfin]
  refine ⟨hproj ▸ sb_smul _ hsum, ?_⟩
  rw [hproj, hU, hip, smul_smul, inv_mul_cancel_left₀ hcard]
end Good
end GlobalTheory.SW.TensVac
