-- Prove2me | solution 1 for GlobalTheory.SW.DblPoint.re_hermC_invol_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:03:03.127112+00:00
-- url     : https://prove2.me/submissions/edbdc72c-7fd4-497c-993f-4bd358579fb4

import Mathlib
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Theorems.hex_66.hex_d8.Thm_GlobalTheory_SW_DblPoint_pos_of_upper
import Theorems.hex_69.hex_4d.Thm_GlobalTheory_SW_DblPoint_neg_of_lower
import Theorems.hex_b6.hex_d3.Thm_GlobalTheory_SW_DblPoint_det_aLin_ne_zero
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
import Theorems.hex_65.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_add_right
import Theorems.hex_ec.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_conj
import Theorems.hex_d8.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_sub_left
import Theorems.hex_2e.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_zero_left
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
variable {X}
namespace GlobalTheory.SW.DblPoint
theorem _root_.solution {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom) (τ : X.Ψ)
    {d : Fin r → ℂ} (hd : d ≠ 0) :
    (hermC τ.1 X.Gm (((aLin X x₁ x₂ τ)⁻¹ *
      Matrix.diagonal (fun a : Fin r => (-(sgn X.p0 a : ℝ) : ℂ)) * aLin X x₁ x₂ τ) *ᵥ d) d).re
      < 0 := by
  set A := aLin X x₁ x₂ τ with hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 (det_aLin_ne_zero h₁ h₂ τ)
  set y := A *ᵥ d with hy
  set yp : Fin r → ℂ := fun a => if (a : ℕ) < X.p0 then y a else 0 with hyp
  set ym : Fin r → ℂ := fun a => if (a : ℕ) < X.p0 then 0 else y a with hym
  set d₁ := A⁻¹ *ᵥ yp with hd₁
  set d₂ := A⁻¹ *ᵥ ym with hd₂
  have e₁ : A *ᵥ d₁ = yp := by rw [hd₁, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have e₂ : A *ᵥ d₂ = ym := by rw [hd₂, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hsum : d = d₁ + d₂ := by
    have : yp + ym = y := by
      funext a; simp only [hyp, hym, Pi.add_apply]; split_ifs <;> simp
    rw [hd₁, hd₂, ← mulVec_add, this, hy, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hS : (A⁻¹ * Matrix.diagonal (fun a : Fin r => (-(sgn X.p0 a : ℝ) : ℂ)) * A) *ᵥ d
      = d₂ - d₁ := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hd₁, hd₂, ← mulVec_sub, ← hy]
    congr 1
    funext a
    simp only [mulVec_diagonal, hyp, hym, Pi.sub_apply, sgn]
    split_ifs <;> simp
  have p₁ : d₁ ≠ 0 → 0 < (hermC τ.1 X.Gm d₁ d₁).re := fun h =>
    pos_of_upper h₁ x₂ τ h fun a ha => by rw [← hA, e₁]; simp only [hyp, if_neg ha]
  have p₂ : d₂ ≠ 0 → (hermC τ.1 X.Gm d₂ d₂).re < 0 := fun h =>
    neg_of_lower x₁ h₂ τ h fun a ha => by rw [← hA, e₂]; simp only [hym, if_pos ha]
  have hc : (hermC τ.1 X.Gm d₁ d₂).re = (hermC τ.1 X.Gm d₂ d₁).re := by
    rw [← hermC_conj τ.1 X.Gm_herm d₁ d₂, Complex.conj_re]
  have key : (hermC τ.1 X.Gm (d₂ - d₁) (d₁ + d₂)).re =
      (hermC τ.1 X.Gm d₂ d₂).re - (hermC τ.1 X.Gm d₁ d₁).re := by
    rw [hermC_sub_left, hermC_add_right, hermC_add_right]
    simp only [Complex.sub_re, Complex.add_re, hc]
    ring
  rw [hS]
  rw [← hsum] at key
  rw [key]
  by_cases z₁ : d₁ = 0
  · have z₂ : d₂ ≠ 0 := fun z₂ => hd (by rw [hsum, z₁, z₂, add_zero])
    have := p₂ z₂
    rw [z₁, hermC_zero_left, Complex.zero_re]
    linarith
  · have := p₁ z₁
    by_cases z₂ : d₂ = 0
    · rw [z₂, hermC_zero_left, Complex.zero_re]
      linarith
    · have := p₂ z₂
      linarith
end GlobalTheory.SW.DblPoint
