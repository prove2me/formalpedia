-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_exists_chartData_1b4f227bca6c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T00:44:30.285174+00:00
-- url     : https://prove2.me/submissions/0e854176-eddf-4eef-aa83-60b0f6eca5f4

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Theorems.hex_09.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_homog_zero_66d982ac7feb
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution [DecidableEq K] (y : (Σ k, ι k) → Ω) (A : HermLine ι) (m N : ℕ) (v : Fin N → Ω)
    (hv : ∀ j, v j ∈ chartLat y A.a m) (c : ∀ k, ι k) :
    ∃ (d e : K → ℕ) (G : Fin N → MRing ι), (∀ k, (e k : ℤ) = d k + m * A.a k) ∧
      (∀ j, IsMultiHomog (G j) e) ∧ ∀ j, aeval y (G j) = v j * aeval y (chartMon c d) := by
  classical
  by_cases hc : ∀ k, y ⟨k, c k⟩ ≠ 0
  · choose Nn δ G hG hdeg hGv using fun j =>
      exists_chartForm y c hc (fun k => (m : ℤ) * A.a k) (hv j c hc)
    have hN : ∀ j k, Nn j k ≤ ∑ i, Nn i k := fun j k =>
      Finset.single_le_sum (f := fun i => Nn i k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    set L : K → ℕ := fun k => ∑ i, Nn i k + ((m : ℤ) * A.a k).natAbs with hL
    refine ⟨L, fun k => ((L k : ℤ) + m * A.a k).toNat, fun j => G j * chartMon c (L - Nn j), fun k => ?_,
      fun j => homog_congr (homog_mul (hG j) (homog_chartMon c _)) fun k => ?_, fun j => ?_⟩
    · simp only [hL]
      generalize ∑ i, Nn i k = S
      generalize (m : ℤ) * A.a k = q
      omega
    · have h1 := hdeg j k
      have h2 := hN j k
      simp only [Pi.add_apply, Pi.sub_apply, hL]
      generalize (m : ℤ) * A.a k = q at *
      generalize ∑ i, Nn i k = S at *
      omega
    · rw [map_mul, hGv j, aeval_chartMon, aeval_chartMon, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_add, Pi.sub_apply]
      congr 1
      have h2 := hN j k
      simp only [hL]
      omega
  · push Not at hc
    obtain ⟨k0, hk0⟩ := hc
    refine ⟨fun k => 1 + ((m : ℤ) * A.a k).natAbs, fun k => (((1 + ((m : ℤ) * A.a k).natAbs : ℕ) : ℤ) +
      m * A.a k).toNat, fun _ => 0, fun k => ?_, fun _ => homog_zero _, fun j => ?_⟩
    · dsimp only
      generalize (m : ℤ) * A.a k = q
      omega
    · rw [aeval_chartMon, Finset.prod_eq_zero (Finset.mem_univ k0) (by rw [hk0]; simp)]
      simp
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
