-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_PolynomialInWeights_proof_a5f6052fbb41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:54:15.418837+00:00
-- url     : https://prove2.me/submissions/7e7f8944-8e6b-4dd0-b175-348f87cadd17

import Mathlib
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_31.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPolynomialInWeights
import Theorems.hex_01.hex_39.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_expand_5a6e04f343a5
import Theorems.hex_88.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_totalDegree_C_mul_X_mul_prod_le_18ce8d0c84cc
import Theorems.hex_14.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_lincomb___d6eca3b5a7b8
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm (hessC maDens mdisc)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens integralWith
  MIntegrable)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace PolynomialInWeights
theorem _root_.solution : PolynomialInWeights.Statement := by
  intro X _ _ _ D A F a ha t ht
  classical
  let P : Option (Fin F.m) → LocPot X := fun o =>
    o.elim a fun i => (F.R i).θ + LocPot.ofFun ((F.sys i).ph t)
  let Q : Option (Fin F.m) → LocPot X := fun o => o.elim a fun i => (F.R i).θ
  let w : Option (Fin F.m) → X → ℝ := fun o => o.elim (fun _ => 0) fun i => (F.sys i).ph t
  let B : ℕ → Fin D → Option (Fin F.m) → LocPot X := fun k i => if (i : ℕ) < k then P else Q
  have hsm : ∀ i, A.Smooth ((F.sys i).ph t) := fun i => (F.sys i).smooth t ht.1 (ht.2 i)
  have hP : ∀ o, IsPotential A (P o) := by
    rintro (_ | i)
    · exact ha
    · exact ReciprocityTheory.AnForm.M.isPotentialAdd A _ _ (F.R i).θ_pot
        (ReciprocityTheory.AnForm.M.isPotential_ofFun A _ (hsm i))
  have hQ : ∀ o, IsPotential A (Q o) := by
    rintro (_ | i)
    · exact ha
    · exact (F.R i).θ_pot
  have hB : ∀ k i o, IsPotential A (B k i o) := by
    intro k i o
    by_cases hik : (i : ℕ) < k
    · simp only [B, if_pos hik]; exact hP o
    · simp only [B, if_neg hik]; exact hQ o
  have hw : ∀ o j, ContinuousOn (fun y => w o ((A.chart j).symm y)) (A.chart j).target := by
    rintro (_ | i) j
    · exact continuousOn_const
    · have := ((hsm i) j).continuousOn
      rw [Set.preimage_univ, Set.inter_univ] at this
      exact this
  have hPφ : ∀ x b z, (F.coefForm a x t).φ b z = ∑ o, x o * (P o).φ b z := by
    intro x b z
    show (F.chernForm (fun i => x (some i)) t).φ b z + x none * a.φ b z = _
    rw [Family.chernForm, lincomb_φ, Fintype.sum_option, add_comm]
    rfl
  have hQφ : ∀ x b z, (F.coefRefForm a x).φ b z = ∑ o, x o * (Q o).φ b z := by
    intro x b z
    show (lincomb F.m (fun i => x (some i)) (fun i => (F.R i).θ)).φ b z + x none * a.φ b z = _
    rw [lincomb_φ, Fintype.sum_option, add_comm]
    rfl
  refine ⟨∑ k ∈ Finset.range (D + 1), ∑ o, ∑ σ : Fin D → Option (Fin F.m),
    MvPolynomial.C (mInt A (fun i => B k i (σ i)) (w o)) *
      (MvPolynomial.X o * ∏ i, MvPolynomial.X (σ i)), ?_, ?_⟩
  · exact MvPolynomial.totalDegree_finsetSum_le fun k _ =>
      MvPolynomial.totalDegree_finsetSum_le fun o _ =>
        MvPolynomial.totalDegree_finsetSum_le fun σ _ => totalDegree_C_mul_X_mul_prod_le _ _ _
  · intro x
    simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
    unfold Family.weightEnergy
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mInt_expand A _ (B k) (hB k) x ?_ _ w hw ?_]
    · refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun σ _ => ?_
      ring
    · intro i b z
      by_cases hik : (i : ℕ) < k
      · simp only [B, if_pos hik]; exact hPφ x b z
      · simp only [B, if_neg hik]; exact hQφ x b z
    · intro p
      simp [Family.coefWeight, Fintype.sum_option, w]
end PolynomialInWeights
end GroundTheory.Heights₂.Heights.AnalyticLimit
