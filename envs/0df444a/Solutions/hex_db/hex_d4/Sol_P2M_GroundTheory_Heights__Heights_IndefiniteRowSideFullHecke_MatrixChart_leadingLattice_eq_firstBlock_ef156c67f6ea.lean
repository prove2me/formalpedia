-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_leadingLattice_eq_firstBlock_ef156c67f6ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:57.324146+00:00
-- url     : https://prove2.me/submissions/d622c158-3bf0-4fc6-b1fa-5f56c424cb0f

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock
import Theorems.hex_4d.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_zero_7536586050ef
import Theorems.hex_93.hex_be.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_add_65bcd63d6138
import Theorems.hex_ad.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_smul_c44289067625
import Theorems.hex_81.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_single_ad3547b74b0a
import Theorems.hex_ce.hex_30.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_intVecC_eq_sum_8310047e9bcc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
open Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
theorem _root_.solution {g r : ℕ} (hr : r ≤ g) :
    GroundTheory.Heights₂.Heights.leadingLattice g r = (firstBlock hr : Set (Fin g → ℂ)) := by
  ext w
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [intVecC_eq_sum, SetLike.mem_coe]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : k.val < r
    · obtain ⟨j, rfl⟩ : ∃ j : Fin r, Fin.castLE hr j = k := ⟨⟨k, hk⟩, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [ha k (not_lt.mp hk), zero_smul]
      exact zero_mem _
  · intro hw
    rw [SetLike.mem_coe, firstBlock] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      refine ⟨Pi.single (Fin.castLE hr j) 1, fun k hk => Pi.single_eq_of_ne ?_ _,
        (intVecC_single _).symm⟩
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castLE] at this
      omega
    | zero => exact ⟨0, fun _ _ => rfl, intVecC_zero.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨a', ha', rfl⟩ := hy
      exact ⟨a + a', fun k hk => by simp [ha k hk, ha' k hk], (intVecC_add a a').symm⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨c • a, fun k hk => by simp [ha k hk], (intVecC_smul c a).symm⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
