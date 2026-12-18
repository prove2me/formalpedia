-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Top.real_tower_convergence_I2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T10:31:58.866351+00:00
-- url     : https://prove2.me/submissions/80ee89e8-4c23-4bf1-958a-0c0fddb535ab

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreementStatement
import Definitions.hex_57.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerConvI2
import Theorems.hex_f3.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Top_ConvergenceI2_sum_abs_gapS_le
import Theorems.hex_5b.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Top_ConvergenceI2_l1_sub_smul_le
import Theorems.hex_70.hex_63.Thm_GlobalTheory_T_real_tower_arith_agreement
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open ConvergenceI2
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution : PB.AgreementPos → PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) (R : RealTower T), T.Conv II ∧ T.I2 II := by
  intro hAg hIn II hII Ψ _ _ N T R
  have hpos : ∀ c, 0 < (R.Sys c).t₀ := fun c => ((R.Sys c).reg none).1
  refine ⟨fun B c => ?_, fun abelian₂ => ?_⟩
  · obtain ⟨C₃, s₀, -, h⟩ := hAg hIn (dimFl Ψ N) (Option (Ψ × Fin N)) (R.Sys c) 0 (hpos c)
    have hc := (h II hII (T.M B c).K (T.M B c).ι (T.M B c).P (R.tie B c).Re).1
    exact ((GlobalTheory.T.real_tower_arith_agreement hIn II hII Ψ N (T.M B c) (R.Sys c) (R.n c) (R.tie B c) 0 0).2.2 hc (hpos c)).1
  · have hex := fun c => hAg hIn (dimFl Ψ N) (Option (Ψ × Fin N)) (R.Sys c) (2 * (abelian₂ + l1 T.nu) + 1) (hpos c)
    choose C₃ s₀ hs₀ h using hex
    have hne : (Finset.univ : Finset T.Comp).Nonempty := Finset.univ_nonempty
    have hinf : 0 < Finset.univ.inf' hne s₀ := (Finset.lt_inf'_iff hne).2 fun c _ => hs₀ c
    refine ⟨min 1 (Finset.univ.inf' hne s₀), lt_min one_pos hinf, ∑ c, |C₃ c|, ?_⟩
    intro B _ c lam s hl hs hs1 _
    have hs_one : s ≤ 1 := hs1.trans (min_le_left _ _)
    have hs_c : s ≤ s₀ c := (hs1.trans (min_le_right _ _)).trans (Finset.inf'_le _ (Finset.mem_univ c))
    have hA := h c II hII (T.M B c).K (T.M B c).ι (T.M B c).P (R.tie B c).Re
    obtain ⟨ht, hb⟩ := hA.2 s hs hs_c
    have key := GlobalTheory.T.real_tower_arith_agreement hIn II hII Ψ N (T.M B c) (R.Sys c) (R.n c) (R.tie B c) (T.lamS lam s) s
    have e1 := key.2.1 _ (Real.exp_pos _) ht
    have e2 := (key.2.2 hA.1 (hpos c)).2
    have hk : (1 : ℝ) ≤ ((T.M B c).kA : ℝ) := by exact_mod_cast (T.M B c).kA_pos
    have hu : |s / ((T.M B c).kA : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hs.le (by linarith))]
      exact (div_le_one (by linarith)).2 (hs_one.trans hk)
    have hsum : ∑ o, |PB.gapS (fun x : Ψ × Fin N => T.lamS lam s x.1 x.2) (s / ((T.M B c).kA : ℝ)) o| ≤
        2 * (abelian₂ + l1 T.nu) + 1 := by
      have h1 := sum_abs_gapS_le (T.lamS lam s) (s / ((T.M B c).kA : ℝ))
      have h2 : l1 (T.lamS lam s) ≤ l1 lam + l1 T.nu := l1_sub_smul_le lam T.nu s hs.le hs_one
      linarith
    have hfin := hb _ hsum
    rw [← e1, ← e2] at hfin
    have hn : (1 : ℝ) ≤ (R.n c : ℝ) := by exact_mod_cast key.1
    have hC : C₃ c ≤ ∑ c, |C₃ c| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |C₃ c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c))
    set a := (T.M B c).arFun II (Real.exp (-(s ^ 2)⁻¹)) (linA (T.lamS lam s) s ^ (dimFl Ψ N + 1)) with ha
    set p := (T.M B c).PP II (linA (T.lamS lam s) s ^ (dimFl Ψ N + 1)) with hp
    have h3 : |a - p| ≤ (R.n c : ℝ) * |a - p| := le_mul_of_one_le_left (abs_nonneg _) hn
    have h4 : (R.n c : ℝ) * |a - p| = |(R.n c : ℝ) * a - (R.n c : ℝ) * p| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (R.n c : ℝ))]
    have h5 : C₃ c * s ≤ (∑ c, |C₃ c|) * s := mul_le_mul_of_nonneg_right hC hs.le
    show |a - p| ≤ _
    linarith
end GlobalTheory.CompanionTheory.Ar.Top
