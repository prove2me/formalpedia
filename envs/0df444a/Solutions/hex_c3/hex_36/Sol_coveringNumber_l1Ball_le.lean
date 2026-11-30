-- Prove2me | solution 1 for coveringNumber_l1Ball_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:08:59.890323+00:00
-- url     : https://prove2.me/submissions/ec5675a3-8b14-47ac-bd2c-b701bccafc97

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Theorems.hex_e9.hex_f9.Thm_avg_embed
import Theorems.hex_b8.hex_4e.Thm_l1Net_card_le
import Theorems.hex_f1.hex_34.Thm_P2M_exists_avg__close_a5a0cedbbc65

set_option autoImplicit false
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}
theorem _root_.solution {R eps : ℝ} (hR : 0 ≤ R) (hε : 0 < eps) :
    coveringNumber eps (l1Ball (d := d) R) ≤ (2 * d + 1) ^ (⌈R ^ 2 / eps ^ 2⌉₊) := by
  classical
  -- handle R = 0 separately
  by_cases hR0 : R = 0
  · subst hR0
    -- l1Ball 0 = {0}
    have hnet : IsENet ({0} : Finset (EuclideanSpace ℝ (Fin d))) eps (l1Ball (d := d) 0) := by
      intro x hx
      have hxeq0 : x = 0 := by
        have hle : l1norm x ≤ 0 := hx
        have hnonneg : 0 ≤ l1norm x := Finset.sum_nonneg (fun i _ => norm_nonneg _)
        have hl1zero : l1norm x = 0 := le_antisymm hle hnonneg
        -- if l1norm x = 0, then x=0
        ext i
        have hcoord : ‖x i‖ = 0 := by
          have hsum : ∑ j, ‖x j‖ = 0 := hl1zero
          exact Finset.sum_eq_zero_iff_of_nonneg (fun j _ => norm_nonneg _) |>.1 hsum i (by simp)
        exact norm_eq_zero.1 hcoord
      subst hxeq0
      exact Set.mem_iUnion₂.mpr ⟨0, by simp, Metric.mem_closedBall_self (by linarith)⟩
    simpa using (coveringNumber_le_card hnet)
  · have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
    set k : ℕ := ⌈R ^ 2 / eps ^ 2⌉₊ with hk
    -- build the net
    let N : Finset (EuclideanSpace ℝ (Fin d)) := l1Net (d := d) R k
    have hcard : (N.card : WithTop ℕ) ≤ (2 * d + 1) ^ k := by
      exact_mod_cast (l1Net_card_le (d := d) R k)
    -- show N is an eps-net
    have hnet : IsENet N eps (l1Ball (d := d) R) := by
      intro θ hθ
      -- choose f with avg close
      have hk' : R ^ 2 ≤ (k : ℝ) * eps ^ 2 := by
        -- from k = ceil
        have := Nat.le_ceil (R ^ 2 / eps ^ 2)
        -- rearrange
        have hk' : (R ^ 2 / eps ^ 2) ≤ k := by
          simpa [hk] using this
        have hk'' : R ^ 2 ≤ (k : ℝ) * eps ^ 2 := by
          have hε2 : 0 < eps ^ 2 := by nlinarith
          have := (div_le_iff₀ hε2).1 hk'
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        exact hk''
      obtain ⟨f, hf⟩ := exists_avgθ_close (θ := θ) (R := R) (eps := eps) hRpos hε hθ k hk'
      -- map to N using embed
      let g : Fin k → Option (Fin d × Bool) := fun i => embed θ (f i)
      have hmem : avg R k g ∈ N := by
        -- by definition of N
        have : avg R k g ∈ Finset.univ.image (avg R k) := by
          exact Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
        simp only [N, l1Net, this]
      -- conclude
      have hdist : dist θ (avg R k g) ≤ eps := by
        -- use avg_embed and dist_comm
        have heq : avg R k g = avgθ θ R k f := avg_embed θ R k f
        rw [heq, dist_comm]
        exact hf
      exact Set.mem_iUnion₂.mpr ⟨_, hmem, Metric.mem_closedBall.mpr hdist⟩
    -- finish with coveringNumber_le_card
    exact (coveringNumber_le_card hnet).trans hcard
