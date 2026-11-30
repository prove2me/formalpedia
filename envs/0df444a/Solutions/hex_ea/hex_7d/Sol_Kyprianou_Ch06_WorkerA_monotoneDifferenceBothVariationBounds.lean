-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.monotoneDifferenceBothVariationBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:37:09.293389+00:00
-- url     : https://prove2.me/submissions/979b7d52-fa0f-4cda-9db5-3243d462e863

import Theorems.hex_df.hex_38.Thm_Kyprianou_Ch06_WorkerA_monotonePathPartitionVariationBound
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution (f g : NNReal → Real) (hf : Monotone f) (hg : Monotone g) :
    LocallyBoundedVariationOn (fun t => f t - g t) univ ∧
    (∀ T : NNReal, ∃ C : Real, 0 ≤ C ∧
      ∀ (n : Nat) (times : Fin (n+1) → NNReal),
        StrictMono times → times (Fin.last n) ≤ T →
        (∑ i : Fin n, |(f (times i.succ)-g (times i.succ)) -
          (f (times i.castSucc)-g (times i.castSucc))|) ≤ C) := by
  have hstep (a b : NNReal) (hab : a ≤ b) :
      |(f b-g b)-(f a-g a)| ≤ (f b-f a)+(g b-g a) := by
    have he : (f b-g b)-(f a-g a) = (f b-f a) + -(g b-g a) := by ring
    rw [he]
    calc
      _ ≤ |f b-f a| + |-(g b-g a)| := abs_add_le _ _
      _ = _ := by rw [abs_neg,abs_of_nonneg (sub_nonneg.mpr (hf hab)),
        abs_of_nonneg (sub_nonneg.mpr (hg hab))]
  constructor
  · intro a b ha hb
    apply ne_of_lt
    have hle : eVariationOn (fun t => f t-g t) (univ ∩ Icc a b) ≤
        ENNReal.ofReal ((f b-f a)+(g b-g a)) := by
      apply iSup_le
      rintro ⟨n,⟨u,hu,us⟩⟩
      calc
        _ ≤ ∑ i ∈ Finset.range n,
          ENNReal.ofReal ((f (u (i+1))-f (u i))+(g (u (i+1))-g (u i))) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [edist_dist,Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal (hstep _ _ (hu (Nat.le_succ i)))
        _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
          ((f (u (i+1))-f (u i))+(g (u (i+1))-g (u i)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i hi
          exact add_nonneg (sub_nonneg.mpr (hf (hu (Nat.le_succ i))))
            (sub_nonneg.mpr (hg (hu (Nat.le_succ i))))
        _ = ENNReal.ofReal ((f (u n)-f (u 0))+(g (u n)-g (u 0))) := by
          rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun i => f (u i)),
            Finset.sum_range_sub (fun i => g (u i))]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (add_le_add
          (sub_le_sub (hf (us n).2.2) (hf (us 0).2.1))
          (sub_le_sub (hg (us n).2.2) (hg (us 0).2.1)))
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · intro T
    obtain ⟨C,hC,hfC⟩ := WorkerA.monotonePathPartitionVariationBound f hf T
    obtain ⟨D,hD,hgD⟩ := WorkerA.monotonePathPartitionVariationBound g hg T
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    intro n times ht hT
    calc
      _ ≤ ∑ i : Fin n, (|f (times i.succ)-f (times i.castSucc)| +
          |g (times i.succ)-g (times i.castSucc)|) := by
        apply Finset.sum_le_sum
        intro i hi
        have hh := ht.monotone (Fin.castSucc_le_succ i)
        simpa only [abs_of_nonneg (sub_nonneg.mpr (hf hh)),
          abs_of_nonneg (sub_nonneg.mpr (hg hh))] using hstep _ _ hh
      _ ≤ C+D := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (hfC n times ht hT) (hgD n times ht hT)
