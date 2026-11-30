-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_cusp_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:45:37.176082+00:00
-- url     : https://prove2.me/submissions/0ed284e2-c602-4feb-8543-9e3a954204a5

import Mathlib
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Theorems.hex_8f.hex_60.Thm_GroundTheory_Arith_Abelian_notScalable_vc
import Theorems.hex_56.hex_50.Thm_GroundTheory_Arith_Abelian_knBound_of_no_tangent
import Theorems.hex_39.hex_dd.Thm_GroundTheory_Arith_Abelian_kodairaNeron_bound_of_pi_sq_dvd_a6
import Theorems.hex_04.hex_0e.Thm_GroundTheory_Arith_Abelian_KNBound_mono
import Theorems.hex_4d.hex_7f.Thm_GroundTheory_Arith_Abelian_KNBound_of_vc
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_cc.hex_65.Thm_P2M_GroundTheory_Arith_Abelian_vc___one_f832d54f33a8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hΔ : W.Δ ≠ 0) (hmin : ∀ C : VariableChange 𝒪, ¬Scalable π (C • W))
    (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄) (h6 : π ^ 2 ∣ W.a₆) (hb₂ : π ∣ W.b₂) : KNBound K W 4 := by
  have d6 : π ∣ W.a₆ := (dvd_pow_self π two_ne_zero).trans h6
  by_cases hex : ∃ s : 𝒪, π ∣ s ^ 2 + W.a₁ * s - W.a₂
  · obtain ⟨s, hs⟩ := hex
    refine KNBound.of_vc K W ⟨1, 0, s, 0⟩ ?_
    have e1 : ((⟨1, 0, s, 0⟩ : VariableChange 𝒪) • W).a₁ = W.a₁ + 2 * s := by
      simp [variableChange_a₁]
    have e2 : ((⟨1, 0, s, 0⟩ : VariableChange 𝒪) • W).a₂ = -(s ^ 2 + W.a₁ * s - W.a₂) := by
      simp [variableChange_a₂]; ring
    have e3 : ((⟨1, 0, s, 0⟩ : VariableChange 𝒪) • W).a₃ = W.a₃ := by
      simp [variableChange_a₃]
    have e4 : ((⟨1, 0, s, 0⟩ : VariableChange 𝒪) • W).a₄ = W.a₄ - s * W.a₃ := by
      simp [variableChange_a₄]
    have e6 : ((⟨1, 0, s, 0⟩ : VariableChange 𝒪) • W).a₆ = W.a₆ := by
      simp [variableChange_a₆]
    have d1 : π ∣ W.a₁ + 2 * s := by
      apply hπ.prime.dvd_of_dvd_pow (n := 2)
      have : (W.a₁ + 2 * s) ^ 2 = W.b₂ + 4 * (s ^ 2 + W.a₁ * s - W.a₂) := by
        rw [WeierstrassCurve.b₂]; ring
      rw [this]
      exact dvd_add hb₂ (dvd_mul_of_dvd_right hs 4)
    refine kodairaNeron_bound_of_pi_sq_dvd_a6 K _ hπ (by rwa [vc_Δ_one]) (notScalable_vc hmin _) (by rw [e1]; exact d1)
      (by rw [e2]; exact hs.neg_right) (by rw [e3]; exact h3)
      (by rw [e4]; exact dvd_sub h4 (dvd_mul_of_dvd_right h3 s)) (by rw [e6]; exact h6)
  · push Not at hex
    exact (knBound_of_no_tangent K W hπ h3 h4 d6 hex).mono K (by norm_num)
end GroundTheory.Arith.Abelian
