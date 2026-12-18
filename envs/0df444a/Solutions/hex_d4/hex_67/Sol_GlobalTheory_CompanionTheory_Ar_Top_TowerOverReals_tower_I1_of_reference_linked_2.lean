-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Top.TowerOverReals.tower_I1_of_reference_linked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T10:31:56.133787+00:00
-- url     : https://prove2.me/submissions/6fc7be8e-d5d5-4177-913d-aa97ce5552a8

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_e3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreementStatement
import Definitions.hex_3a.hex_79.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PolarizationPolynomialCoeffBoundStatement
import Definitions.hex_4c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerI1
import Theorems.hex_66.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Top_TowerOverReals_abs_le_coeff
import Theorems.hex_4b.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Top_TowerOverReals_PP_monomial_of_ne
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_70.hex_63.Thm_GlobalTheory_T_real_tower_arith_agreement
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.TowerOverReals
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.TowerOverReals
theorem _root_.solution : PB.Coefficients → PB.AgreementPos → PB.Inputs → ∀ II : IntersectionSystem,
    IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N)
    (R : RealTower T), R.RefLinked II → T.I1 II := by
  intro hCo hAg hI II hII Ψ _ _ N T R hL
  obtain ⟨Cl, thH, Pfix, hth, hlink⟩ := hL
  have hpos : ∀ c, 0 < (R.Sys c).t₀ := fun c => ((R.Sys c).reg none).1
  choose C₂ hC₂ using fun c => hCo hI (dimFl Ψ N) N Ψ (R.Sys c) (thH c) (hth c)
  set A : ℝ := ∑ c, ∑ m ∈ (Pfix c).support, |coeff m (Pfix c)| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAle : ∀ c m, |coeff m (Pfix c)| ≤ A := by
    intro c m
    by_cases hm : m ∈ (Pfix c).support
    · calc |coeff m (Pfix c)| ≤ ∑ m ∈ (Pfix c).support, |coeff m (Pfix c)| :=
            Finset.single_le_sum (f := fun m => |coeff m (Pfix c)|) (fun _ _ => abs_nonneg _) hm
        _ ≤ A := Finset.single_le_sum (f := fun c => ∑ m ∈ (Pfix c).support, |coeff m (Pfix c)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    · rw [notMem_support_iff.1 hm, abs_zero]
      exact hA0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hS0 : 0 ≤ ∑ c, |C₂ c| * |Cl| := Finset.sum_nonneg fun _ _ => by positivity
  unfold RootTower.I1
  refine ⟨A / Real.log 2 + ∑ c, |C₂ c| * |Cl|, fun B hB c m => ?_⟩
  have hlogB : Real.log 2 ≤ Real.log B := Real.log_le_log two_pos (by exact_mod_cast hB)
  have hlog0 : 0 ≤ Real.log B := hl2.le.trans hlogB
  by_cases hm : m.degree = dimFl Ψ N + 1
  · obtain ⟨C₃, s₀, -, hag⟩ := hAg hI _ _ (R.Sys c) 0 (hpos c)
    have htend := (hag II hII _ _ _ (R.tie B c).Re).1
    have hnum := GlobalTheory.T.real_tower_arith_agreement hI II hII Ψ N (T.M B c) (R.Sys c) (R.n c) (R.tie B c)
    have hle := abs_le_coeff (dimFl Ψ N + 1) ((T.M B c).PP II) (R.n c) (T.M B c).kA (hnum 0 0).1
      (T.M B c).kA_pos ((R.tie B c).Re.PB II) (fun lam s => ((hnum lam s).2.2 htend (hpos c)).2) m hm
    obtain ⟨K, iK, ι, iι, P, Re, Re', Sf, α, H, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hlink B hB c
    have hd := ((hC₂ c II hII K ι P Re).2 Re' Sf α H h3 h4 h5 h6 h7 h8).1 m
    rw [h1, h2] at hd
    have hsum0 : 0 ≤ ∑ p ∈ Sf, α p * Real.log p :=
      Finset.sum_nonneg fun p hp => mul_nonneg (h4 p hp).2 (Real.log_natCast_nonneg p)
    have hd2 : |coeff m ((R.tie B c).Re.PBs II) - coeff m (Pfix c)| ≤ |C₂ c| * |Cl| * Real.log B := by
      calc _ ≤ C₂ c * ∑ p ∈ Sf, α p * Real.log p := hd
        _ ≤ |C₂ c| * ∑ p ∈ Sf, α p * Real.log p := mul_le_mul_of_nonneg_right (le_abs_self _) hsum0
        _ ≤ |C₂ c| * (|Cl| * Real.log B) := mul_le_mul_of_nonneg_left
            (h9.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlog0)) (abs_nonneg _)
        _ = _ := by ring
    have hc1 : |coeff m ((R.tie B c).Re.PBs II)| ≤ A + |C₂ c| * |Cl| * Real.log B := by
      have := abs_sub_abs_le_abs_sub (coeff m ((R.tie B c).Re.PBs II)) (coeff m (Pfix c))
      linarith [hAle c m]
    have hA2 : A ≤ A / Real.log 2 * Real.log B := by
      calc A = A / Real.log 2 * Real.log 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogB (by positivity)
    have hS : |C₂ c| * |Cl| ≤ ∑ c, |C₂ c| * |Cl| :=
      Finset.single_le_sum (f := fun c => |C₂ c| * |Cl|) (fun _ _ => by positivity) (Finset.mem_univ c)
    have hS2 := mul_le_mul_of_nonneg_right hS hlog0
    calc _ ≤ |coeff m ((R.tie B c).Re.PBs II)| := hle
      _ ≤ A + |C₂ c| * |Cl| * Real.log B := hc1
      _ ≤ _ := by rw [add_mul]; linarith
  · rw [PP_monomial_of_ne II _ m hm, abs_zero]
    exact mul_nonneg (add_nonneg (by positivity) hS0) hlog0
end GlobalTheory.CompanionTheory.Ar.Top.TowerOverReals
