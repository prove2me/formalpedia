-- Prove2me | solution 1 for GlobalTheory.SW.DiagSplit.doubled_lattice_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:56.177862+00:00
-- url     : https://prove2.me/submissions/ff480092-cd27-47d0-9ab6-f66bd27e9e89

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Theorems.hex_93.hex_9f.Thm_GlobalTheory_SW_DiagSplit_exists_section
import Theorems.hex_dd.hex_00.Thm_GlobalTheory_SW_DiagSplit_pair_add_left
import Theorems.hex_fc.hex_61.Thm_GlobalTheory_SW_DiagSplit_pair_sub_left
import Theorems.hex_b3.hex_23.Thm_GlobalTheory_SW_DiagSplit_pair_vecMul
import Theorems.hex_13.hex_08.Thm_GlobalTheory_SW_DiagSplit_ccT_add
import Theorems.hex_02.hex_e6.Thm_GlobalTheory_SW_DiagSplit_ccT_sub
import Theorems.hex_42.hex_d6.Thm_GlobalTheory_SW_DiagSplit_ccT_smul
import Theorems.hex_44.hex_3b.Thm_GlobalTheory_SW_DiagSplit_ccT_skew
import Theorems.hex_1f.hex_14.Thm_GlobalTheory_SW_DiagSplit_isUnit_det_skew
import Theorems.hex_c7.hex_8a.Thm_GlobalTheory_SW_DiagSplit_mem_iff
import Theorems.hex_4d.hex_7d.Thm_GlobalTheory_SW_DiagSplit_mem_inf_iff
import Theorems.hex_70.hex_5f.Thm_GlobalTheory_SW_DiagSplit_vecMul_dblT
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


section
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW.DiagSplit
section Algebra
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
end Algebra
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
variable [IsCMField E]
variable (X : Data E r)
variable {X}
private theorem ccT_mul_siegel_theta_transformation (M N : Matrix (Fin r) (Fin r) E) : ccT (M * N) = ccT N * ccT M := by
  ext i j
  simp [ccT, cc, Matrix.mul_apply, map_sum, map_mul, mul_comm]
private theorem ccT_one_fin_r : ccT (1 : Matrix (Fin r) (Fin r) E) = 1 := by
  simp only [ccT]
  rw [Matrix.map_one _ (by simp [cc]) (by simp [cc]), Matrix.transpose_one]
private theorem ccT_ccT_siegel_theta_transformation (M : Matrix (Fin r) (Fin r) E) : ccT (ccT M) = M := by
  ext i j
  simp [ccT, cc]
private theorem pair_smul_left_eq_mul (c : E) (x y : Fin r → E) : pair (c • x) y = c * pair x y := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
private theorem pair_vecMul_right_eq_ccT (x y : Fin r → E) (N : Matrix (Fin r) (Fin r) E) :
    pair x (y ᵥ* N) = pair (x ᵥ* ccT N) y := by
  rw [pair_vecMul, ccT_ccT_siegel_theta_transformation]
end GlobalTheory.SW.DiagSplit
end

set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DiagSplit
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
variable [IsCMField E]
variable (X : Data E r)
variable {X}
namespace GlobalTheory.SW.DiagSplit
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), ∀ w : E, IsIntegral ℤ w → w + cc w = 1 → ∀ L₁ L₂ : Lt E r, SelfD X L₁ → SelfD X L₂ → ∃ β : Matrix (Fin r) (Fin r) E, ccT β = β ∧ ∀ d b : Fin r → E, ((∃ y₁ ∈ L₁, ∃ y₂ ∈ L₂, Sum.elim y₁ y₂ ᵥ* dblT X = Sum.elim d b) ↔ (d ∈ L₁ ⊔ L₂ ∧ ∀ d' ∈ L₁ ⊔ L₂, ∃ k : ℤ, Algebra.trace ℚ E (∑ a, (b - d ᵥ* β) a * cc (d' a)) = k)) := by
  intro E _ _ _ r X w hw hw1 L₁ L₂ h₁ h₂
  obtain ⟨A, hA⟩ := exists_section L₁ L₂ h₁.1 h₂.1
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : Matrix (Fin r) (Fin r) E, β₀ = (A - (1 / 2 : E) • 1) * skew X :=
    ⟨_, rfl⟩
  have hwcc : cc w = 1 - w := eq_sub_of_add_eq' hw1
  have hcc1 : cc (1 - w) = w := by
    have h := hwcc
    simp only [cc] at h ⊢
    rw [map_sub, map_one, h]
    ring
  have hhalf : cc (1 / 2 : E) = 1 / 2 := by simp [cc]
  have hD : ccT β₀ - β₀ = (A - 1) * skew X * ccT (A - 1) - A * skew X * ccT A := by
    rw [hβ₀]
    simp only [ccT_mul_siegel_theta_transformation, ccT_skew, ccT_sub, ccT_smul, ccT_one_fin_r, hhalf, sub_mul, mul_sub,
      Matrix.smul_mul, one_mul, mul_one, neg_mul]
    module
  have hvA : ∀ d : Fin r → E, d ᵥ* β₀ = (d ᵥ* A - (1 / 2 : E) • d) ᵥ* skew X := by
    intro d
    rw [hβ₀, ← Matrix.vecMul_vecMul, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hsmul : ∀ {L : Lt E r} {y : Fin r → E}, y ∈ L → w • y ∈ L := by
    intro L y hy
    exact L.smul_mem (⟨w, hw⟩ : 𝓞 E) hy
  have hA1 : ∀ z : Fin r → E, z ᵥ* (A - 1) = z ᵥ* A - z := fun z => by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
  have hcorr : ∀ d ∈ L₁ ⊔ L₂, ∀ d' ∈ L₁ ⊔ L₂,
      pair (d ᵥ* ((1 - w) • β₀ + w • ccT β₀) - d ᵥ* β₀) d' ∈ intTr E := by
    intro d hd d' hd'
    have e1 : d ᵥ* ((1 - w) • β₀ + w • ccT β₀) - d ᵥ* β₀ = w • (d ᵥ* (ccT β₀ - β₀)) := by
      rw [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul, Matrix.vecMul_sub]
      module
    have e2 : ∀ N : Matrix (Fin r) (Fin r) E, pair (d ᵥ* (N * skew X * ccT N)) d' =
        pair ((d ᵥ* N) ᵥ* skew X) (d' ᵥ* N) := by
      intro N
      rw [pair_vecMul_right_eq_ccT, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rw [e1, pair_smul_left_eq_mul, hD, Matrix.vecMul_sub, pair_sub_left, e2, e2, mul_sub,
      ← pair_smul_left_eq_mul, ← pair_smul_left_eq_mul, ← Matrix.smul_vecMul, ← Matrix.smul_vecMul,
      hA1, hA1]
    have m₂ : (w • d) ᵥ* A - w • d ∈ L₂ := by
      rw [Matrix.smul_vecMul, ← smul_sub]
      exact hsmul (hA d hd).2
    have m₁ : (w • d) ᵥ* A ∈ L₁ := by
      rw [Matrix.smul_vecMul]
      exact hsmul (hA d hd).1
    have k₂ := (mem_iff h₂ _).mp m₂ (d' ᵥ* A - d') (hA d' hd').2
    have k₁ := (mem_iff h₁ _).mp m₁ (d' ᵥ* A) (hA d' hd').1
    simp only [Matrix.smul_vecMul] at k₁ k₂ ⊢
    exact sub_mem k₂ k₁
  refine ⟨(1 - w) • β₀ + w • ccT β₀, ?_, fun d b => ?_⟩
  · rw [ccT_add, ccT_smul, ccT_smul, ccT_ccT_siegel_theta_transformation, hcc1, hwcc, add_comm]
  have hmem : (∀ d' ∈ L₁ ⊔ L₂, ∃ k : ℤ, Algebra.trace ℚ E
      (∑ a, (b - d ᵥ* ((1 - w) • β₀ + w • ccT β₀)) a * cc (d' a)) = k) ↔
      ∀ d' ∈ L₁ ⊔ L₂, pair (b - d ᵥ* ((1 - w) • β₀ + w • ccT β₀)) d' ∈ intTr E := Iff.rfl
  rw [hmem]
  constructor
  · rintro ⟨y₁, hy₁, y₂, hy₂, hyb⟩
    rw [vecMul_dblT] at hyb
    have hd : y₁ - y₂ = d := funext fun i => congrFun hyb (Sum.inl i)
    have hb : (1 / 2 : E) • ((y₁ + y₂) ᵥ* skew X) = b := funext fun i => congrFun hyb (Sum.inr i)
    have hdm : d ∈ L₁ ⊔ L₂ :=
      hd ▸ sub_mem (Submodule.mem_sup_left hy₁) (Submodule.mem_sup_right hy₂)
    refine ⟨hdm, fun d' hd' => ?_⟩
    have hz₁ : y₁ - d ᵥ* A ∈ L₁ := sub_mem hy₁ (hA d hdm).1
    have hz₂ : y₁ - d ᵥ* A ∈ L₂ := by
      have e : y₁ - d ᵥ* A = y₂ - (d ᵥ* A - d) := by
        rw [← hd]
        abel
      rw [e]
      exact sub_mem hy₂ (hA d hdm).2
    have hzS : b - d ᵥ* β₀ = (y₁ - d ᵥ* A) ᵥ* skew X := by
      rw [← hb, hvA, ← hd, ← Matrix.smul_vecMul, ← Matrix.sub_vecMul]
      congr 1
      module
    have e : b - d ᵥ* ((1 - w) • β₀ + w • ccT β₀) =
        (b - d ᵥ* β₀) - (d ᵥ* ((1 - w) • β₀ + w • ccT β₀) - d ᵥ* β₀) := by abel
    rw [e, pair_sub_left, hzS]
    exact sub_mem ((mem_inf_iff h₁ h₂ _).mp ⟨hz₁, hz₂⟩ d' hd') (hcorr d hdm d' hd')
  · rintro ⟨hdm, hint⟩
    obtain ⟨z, hzdef⟩ : ∃ z : Fin r → E, z = (b - d ᵥ* β₀) ᵥ* (skew X)⁻¹ := ⟨_, rfl⟩
    have hz : z ᵥ* skew X = b - d ᵥ* β₀ := by
      rw [hzdef, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_det_skew X),
        Matrix.vecMul_one]
    have hzm : z ∈ L₁ ∧ z ∈ L₂ := by
      refine (mem_inf_iff h₁ h₂ z).mpr fun y hy => ?_
      have e : z ᵥ* skew X = (b - d ᵥ* ((1 - w) • β₀ + w • ccT β₀)) +
          (d ᵥ* ((1 - w) • β₀ + w • ccT β₀) - d ᵥ* β₀) := by
        rw [hz]
        abel
      rw [e, pair_add_left]
      exact add_mem (hint y hy) (hcorr d hdm y hy)
    refine ⟨d ᵥ* A + z, add_mem (hA d hdm).1 hzm.1, (d ᵥ* A - d) + z,
      add_mem (hA d hdm).2 hzm.2, ?_⟩
    rw [vecMul_dblT]
    have e3 : (1 / 2 : E) • ((d ᵥ* A + z + (d ᵥ* A - d + z)) ᵥ* skew X) = b := by
      rw [← Matrix.smul_vecMul]
      have e4 : (1 / 2 : E) • (d ᵥ* A + z + (d ᵥ* A - d + z)) = (d ᵥ* A - (1 / 2 : E) • d) + z := by
        module
      rw [e4, Matrix.add_vecMul, ← hvA, hz]
      abel
    rw [e3]
    congr 1
    abel
end GlobalTheory.SW.DiagSplit
