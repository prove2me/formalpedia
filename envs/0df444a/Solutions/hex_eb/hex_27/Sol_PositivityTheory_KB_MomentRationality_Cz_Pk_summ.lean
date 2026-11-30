-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.summ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:10.914856+00:00
-- url     : https://prove2.me/submissions/68736fd5-2f7a-42e4-90db-844fd266ea38

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_44.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_AbsLeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix MeasureTheory Finset
open scoped ENNReal
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
private theorem real_exp_neg_lt_one_of_pos (ε : ℝ) (hε : 0 < ε) : Real.exp (-ε) < 1 := by
  have h := Real.exp_lt_exp.mpr (by linarith : -ε < 0)
  simpa using h
end PositivityTheory.KB.MomentRationality.Cz.Pk
end
end

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Finset
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) :
    ∑' m : Fin N → ℤ, ENNReal.ofReal (Real.exp (-(ε * ∑ i, |(m i : ℝ)|))) ≠ ⊤ := by
  have hs : Summable fun k : ℤ => Real.exp (-(ε * |(k : ℝ)|)) := by
    have g : Summable fun n : ℕ => Real.exp (-ε) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (real_exp_neg_lt_one_of_pos ε hε)
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine g.congr fun n => ?_
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg n)]
      ring
    · refine g.congr fun n => ?_
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      ring
  have ha : ∑' k : ℤ, ENNReal.ofReal (Real.exp (-(ε * |(k : ℝ)|))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs]
    exact ENNReal.ofReal_ne_top
  have hprod : ∀ m : Fin N → ℤ, ENNReal.ofReal (Real.exp (-(ε * ∑ i, |(m i : ℝ)|))) =
      ∏ i, ENNReal.ofReal (Real.exp (-(ε * |(m i : ℝ)|))) := by
    intro m
    have e : -(ε * ∑ i, |(m i : ℝ)|) = ∑ i, -(ε * |(m i : ℝ)|) := by
      rw [Finset.mul_sum, Finset.sum_neg_distrib]
    rw [e, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine ne_top_of_le_ne_top (ENNReal.pow_ne_top (n := N) ha) ?_
  refine iSup_le fun F => ?_
  classical
  let S : Finset ℤ := F.biUnion fun m => Finset.univ.image m
  have hsub : F ⊆ Fintype.piFinset fun _ : Fin N => S := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro i
    exact mem_biUnion.2 ⟨m, hm, mem_image.2 ⟨i, mem_univ _, rfl⟩⟩
  calc ∑ m ∈ F, ENNReal.ofReal (Real.exp (-(ε * ∑ i, |(m i : ℝ)|)))
      ≤ ∑ m ∈ Fintype.piFinset (fun _ : Fin N => S),
          ENNReal.ofReal (Real.exp (-(ε * ∑ i, |(m i : ℝ)|))) :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ m ∈ Fintype.piFinset (fun _ : Fin N => S),
          ∏ i, ENNReal.ofReal (Real.exp (-(ε * |(m i : ℝ)|))) :=
        sum_congr rfl fun m _ => hprod m
    _ = ∏ _i : Fin N, ∑ k ∈ S, ENNReal.ofReal (Real.exp (-(ε * |(k : ℝ)|))) :=
        Finset.sum_prod_piFinset S (fun _ k => ENNReal.ofReal (Real.exp (-(ε * |(k : ℝ)|))))
    _ ≤ ∏ _i : Fin N, ∑' k : ℤ, ENNReal.ofReal (Real.exp (-(ε * |(k : ℝ)|))) :=
        Finset.prod_le_prod' fun _ _ => ENNReal.sum_le_tsum S
    _ = (∑' k : ℤ, ENNReal.ofReal (Real.exp (-(ε * |(k : ℝ)|)))) ^ N := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
end PositivityTheory.KB.MomentRationality.Cz.Pk
