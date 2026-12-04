-- Prove2me | solution 1 for Hlawka310.collision_cases_Split33S2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T18:19:30.97291+00:00
-- url     : https://prove2.me/submissions/52bd8e14-16ff-462e-a272-f57ecbd08a1a

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_40.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_box
import Theorems.hex_58.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s0
import Theorems.hex_86.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s1
import Theorems.hex_0c.hex_64.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s2
import Theorems.hex_f9.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s3
import Theorems.hex_6f.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s4
import Theorems.hex_5c.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s5
import Theorems.hex_da.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s6
import Theorems.hex_01.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s7
import Theorems.hex_4b.hex_41.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s8
import Theorems.hex_ed.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s9
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Theorems.hex_49.hex_60.Thm_Hlawka310_clippedReplaySoundness
import Theorems.hex_f1.hex_94.Thm_Hlawka310_frame_310_bounds

set_option Elab.async false


private theorem HlawkaSchatten.MiddlePrimal.ClippedChartTree.sound : ∀ {n ns nc nb : Nat} {M : HlawkaSchatten.MiddlePrimal.ClippedChartReplay n ns nc nb} {p : Real} {a b q : Rat}
  {grid : HlawkaSchatten.Threshold.PowerGrid n} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3},
  @HlawkaSchatten.MiddlePrimal.ClippedReplayFacts n ns nc nb M p a b q grid X →
    ∀ {R : HlawkaSchatten.MiddlePrimal.RatioRanges},
      R.Contains X
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.orders n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M))
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.signs n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M)) →
        ∀ (tree : HlawkaSchatten.MiddlePrimal.ClippedChartTree ns nc nb),
          @Eq.{1} Bool (@HlawkaSchatten.MiddlePrimal.ClippedChartTree.check n ns nc nb M R tree) Bool.true → False :=
  Hlawka310ClippedReplay.Facts.clippedTreeSound Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.RatioRanges.start_contains : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    (HlawkaSchatten.MiddlePrimal.tailRatioRanges
          (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))).Contains
      X o s :=
  Hlawka310ClippedReplay.Facts.startContains Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.chartFacts_of_triangle_powers : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {a p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) a →
    @LE.le.{0} Real Real.instLE a p →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
          (@Rat.cast.{0} Real Real.instRatCast θ.k) →
        @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
            (@Rat.cast.{0} Real Real.instRatCast θ.d) →
          @LT.lt.{0} Real Real.instLT (@Rat.cast.{0} Real Real.instRatCast θ.A)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) →
            @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                  (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                  (@Rat.cast.{0} Real Real.instRatCast θ.firstTail)) →
              @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                  (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                      (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                    (@Rat.cast.{0} Real Real.instRatCast θ.secondTail)) →
                @LE.le.{0} Real Real.instLE
                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                        (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                          (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
                    (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                        (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                      a) →
                  @LE.le.{0} Real Real.instLE
                      (@OfNat.ofNat.{0} Real (nat_lit 3)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                          (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                      (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                            (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                          (@Rat.cast.{0} Real Real.instRatCast θ.secondTail))
                        a) →
                    HlawkaSchatten.DiagonalCutoff4.OrderedChart p (@Rat.cast.{0} Real Real.instRatCast θ.k)
                        (@Rat.cast.{0} Real Real.instRatCast θ.A) (@Rat.cast.{0} Real Real.instRatCast θ.d) X o s →
                      HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s :=
  Hlawka310ClippedReplay.Facts.chartTrianglePowers Hlawka310.clippedReplaySoundness

@[simp] private theorem HlawkaSchatten.MiddlePrimal.dot_zero : ∀ (z : Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))) → Real),
  @Eq.{1} Real
    (HlawkaSchatten.MiddlePrimal.dotForm
      (@OfNat.ofNat.{0} HlawkaSchatten.MiddlePrimal.FrameForm (nat_lit 0)
        (@Zero.toOfNat0.{0} HlawkaSchatten.MiddlePrimal.FrameForm
          (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) (fun a => Rat)
            fun i => @MulZeroClass.toZero.{0} Rat (@instMulZeroClassOfSemiring.{0} Rat Rat.semiring))))
      z)
    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) :=
  Hlawka310ClippedReplay.Facts.dotZero Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.ordered_chart_small_row_bank : ∀ {p K : Real} {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@Rat.cast.{0} Real Real.instRatCast θ.k) →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (@Rat.cast.{0} Real Real.instRatCast θ.d) →
        @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast θ.A)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                (@OfNat.ofNat.{0} Real (nat_lit 401523)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 401523) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 401522) (instOfNatNat (nat_lit 401522)))
                      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 401521) (instOfNatNat (nat_lit 401521)))))))
                (@OfNat.ofNat.{0} Real (nat_lit 500000)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 500000) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 499999) (instOfNatNat (nat_lit 499999)))
                      (@Nat.instNeZeroSucc
                        (@OfNat.ofNat.{0} Nat (nat_lit 499998) (instOfNatNat (nat_lit 499998))))))))) →
          @LT.lt.{0} Real Real.instLT (HlawkaSchatten.DiagonalConstruction.tripleDeficit p K X)
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) →
            HlawkaSchatten.MiddlePrimal.SmallRowCutAt p K →
              And
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LT.lt.{0} Real Real.instLT
                    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                    (HlawkaSchatten.DiagonalCutoff4.signedPair X s i
                      (o i
                        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                            (nat_lit 0))))))
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LE.le.{0} Real Real.instLE
                    (@HlawkaSchatten.LinearCertificate.Row.eval
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                      (HlawkaSchatten.MiddlePrimal.smallRow310Rule i) (HlawkaSchatten.MiddlePrimal.chartPoint p X))
                    (@Rat.cast.{0} Real Real.instRatCast
                      (@HlawkaSchatten.LinearCertificate.Row.bound
                        (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                        (HlawkaSchatten.MiddlePrimal.smallRow310Rule i)))) :=
  Hlawka310ClippedReplay.Facts.orderedSmallRows Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.Threshold.rational_rpow_lower : ∀ {x y p : Rat} (a b : HlawkaSchatten.Threshold.LogWitness),
  a.Valid x →
    b.Valid y →
      @LE.le.{0} Rat Rat.instLE (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))) p →
        @LE.le.{0} Rat Rat.instLE (@Int.cast.{0} Rat Rat.instIntCast (@Prod.snd.{0, 0} Int Int b.bounds))
            (@HMul.hMul.{0, 0, 0} Rat Rat Rat (@instHMul.{0} Rat Rat.instMul) p
              (@Int.cast.{0} Rat Rat.instIntCast (@Prod.fst.{0, 0} Int Int a.bounds))) →
          @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast y)
            (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
              (@Rat.cast.{0} Real Real.instRatCast x) (@Rat.cast.{0} Real Real.instRatCast p)) :=
  Hlawka310ClippedReplay.Facts.rationalPowerLower Hlawka310.clippedReplaySoundness




namespace HlawkaSchatten.MiddlePrimal

private theorem asRow_eval (c : FrameForm) (d : ℚ) (z : Fin 16 → ℝ) :
    (asRow c d).eval z=dotForm c z := rfl

private theorem asRow_bound (c : FrameForm) (d : ℚ) : (asRow c d).bound=d := rfl

end HlawkaSchatten.MiddlePrimal
section

open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def clippedListBound {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ)
    (goal : Row 16) : ℚ :=
  (List.ofFn fun i => weights i * (rows i).bound).sum +
    3 * (List.ofFn fun j =>
      |goal.coefficient j - (List.ofFn fun i => weights i * (rows i).coefficient j).sum|).sum

private theorem clippedListBound_eq {m : ℕ} (rows : Fin m → Row 16)
    (weights : Fin m → ℚ) (goal : Row 16) :
    clippedListBound rows weights goal = certificateBound rows weights 3 goal := by
  simp only [clippedListBound, certificateBound, combined, List.sum_ofFn]

private def ClippedReplayLeaf.checkList {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (R : RatioRanges) (leaf : ClippedReplayLeaf ns nc nb) : Bool :=
  (if leaf.objective then decide (3 - 6 * M.core.parameters.k < leaf.lower)
    else decide (0 < leaf.lower)) &&
  (List.finRange leaf.count).all (fun j =>
    decide ((leaf.rules j).Valid M R) && decide (0 ≤ leaf.multipliers j)) &&
  decide (clippedListBound (fun j => (leaf.rules j).row M R) leaf.multipliers (leaf.goal M)
    ≤ (leaf.goal M).bound)

private theorem ClippedReplayLeaf.valid_of_checkList {n ns nc nb : ℕ}
    {M : ClippedChartReplay n ns nc nb} {R : RatioRanges} (leaf : ClippedReplayLeaf ns nc nb)
    (h : leaf.checkList M R = true) : leaf.Valid M R := by
  simp only [ClippedReplayLeaf.checkList, Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · by_cases ho : leaf.objective = true
    · simp only [ho, if_true] at h ⊢
      exact of_decide_eq_true h.1.1
    · simp only [ho, Bool.false_eq_true, if_false] at h ⊢
      exact of_decide_eq_true h.1.1
  · intro j
    have hj := List.all_eq_true.mp h.1.2 j (by simp)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hj).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2⟩
  · rw [← clippedListBound_eq]
    exact of_decide_eq_true h.2

private def ClippedChartTree.checkList {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (R : RatioRanges) : ClippedChartTree ns nc nb → Bool
  | .split i s l r => l.checkList M (R.bisect i s false) && r.checkList M (R.bisect i s true)
  | .order i => decide ((R i).hiM < (R i).loS)
  | .leaf c => c.checkList M R

private theorem ClippedChartTree.check_of_checkList {n ns nc nb : ℕ}
    {M : ClippedChartReplay n ns nc nb} {R : RatioRanges} (tree : ClippedChartTree ns nc nb)
    (h : tree.checkList M R = true) : tree.check M R = true := by
  induction tree generalizing R with
  | split i s l r left right =>
    have checked := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨left checked.1, right checked.2⟩
  | order i => exact h
  | leaf c => exact decide_eq_true (c.valid_of_checkList h)


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def SupportCertificate.PackedValid {n : ℕ} (s : SupportCertificate n) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    (s.weights i ≠ 0 → (s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0)) ∧
  (List.ofFn s.powers).sum ≤ 1

instance instPackedSupportValid {n : ℕ} (s : SupportCertificate n) :
    Decidable s.PackedValid := by
  unfold SupportCertificate.PackedValid
  infer_instance

private theorem packedSupportCertificate_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {coefficients : Fin 3 → ℤ}
    (h : (packedSupportCertificate grid hn q coefficients).PackedValid) :
    (packedSupportCertificate grid hn q coefficients).Valid grid q := by
  let s := packedSupportCertificate grid hn q coefficients
  refine ⟨fun i => ⟨(h.1 i).1, ?_⟩, ?_⟩
  · by_cases hz : s.weights i = 0
    · refine Or.inl ⟨hz, ?_⟩
      change (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q) = 0
      rw [if_pos hz]
    · have checked := (h.1 i).2 hz
      refine Or.inr ⟨checked.1, checked.2, ?_⟩
      change supportPowerUpper grid (s.cells i) q ≤
        (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q)
      rw [if_neg hz]
  · simpa only [List.sum_ofFn] using h.2

private theorem decodeChartSupport_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {word index : ℕ}
    (h : (decodeChartSupport grid hn q word index).witness.PackedValid) :
    (decodeChartSupport grid hn q word index).witness.Valid grid q := by
  exact packedSupportCertificate_valid_of_packed h


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25D8N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115100609891, 10115100609894), (10230621873470, 10230621873473), (10346562074530, 10346562074533),
  (10462919516934, 10462919516937), (10579692524237, 10579692524240), (10696879439305, 10696879439308), (10814478623951, 10814478623954),
  (10932488458581, 10932488458584), (11050907341846, 11050907341849), (11169733690306, 11169733690309), (11288965938099, 11288965938102),
  (11408602536622, 11408602536625), (11528641954220, 11528641954223), (11649082675876, 11649082675879), (11769923202923, 11769923202926),
  (11891162052746, 11891162052749), (12012797758504, 12012797758507), (12134828868853, 12134828868856), (12257253947678, 12257253947681),
  (12380071573829, 12380071573832), (12503280340867, 12503280340870), (12626878856810, 12626878856813), (12750865743894, 12750865743897),
  (12875239638332, 12875239638335), (12999999190078, 12999999190081), (13125143062605, 13125143062608), (13250669932680, 13250669932683),
  (13376578490144, 13376578490147), (13502867437707, 13502867437710), (13629535490730, 13629535490733), (13756581377033, 13756581377036),
  (13884003836689, 13884003836692), (14011801621832, 14011801621835), (14139973496469, 14139973496472), (14268518236292, 14268518236295),
  (14397434628498, 14397434628501), (14526721471610, 14526721471613), (14656377575305, 14656377575308), (14786401760241, 14786401760244),
  (14916792857893, 14916792857896), (15047549710390, 15047549710393), (15178671170351, 15178671170354), (15310156100736, 15310156100739),
  (15442003374686, 15442003374689), (15574211875377, 15574211875380), (15706780495871, 15706780495874), (15839708138975, 15839708138978),
  (15972993717095, 15972993717098), (16106636152103, 16106636152106), (16240634375199, 16240634375202), (16374987326779, 16374987326782),
  (16509693956304, 16509693956307), (16644753222172, 16644753222175), (16780164091596, 16780164091599), (16915925540478, 16915925540481),
  (17052036553289, 17052036553292), (17188496122955, 17188496122958), (17325303250736, 17325303250739), (17462456946115, 17462456946118),
  (17599956226686, 17599956226689), (17737800118048, 17737800118051), (17875987653691, 17875987653694), (18014517874897, 18014517874900),
  (18153389830635, 18153389830638), (18292602577457, 18292602577460), (18432155179402, 18432155179405), (18572046707896, 18572046707899),
  (18712276241657, 18712276241660), (18852842866601, 18852842866604), (18993745675749, 18993745675752), (19134983769136, 19134983769139),
  (19276556253721, 19276556253724), (19418462243303, 19418462243306), (19560700858429, 19560700858432), (19703271226314, 19703271226317),
  (19846172480757, 19846172480760), (19989403762056, 19989403762059), (20132964216934, 20132964216937), (20276852998454, 20276852998457),
  (20421069265943, 20421069265946), (20565612184919, 20565612184922), (20710480927011, 20710480927014), (20855674669890, 20855674669893),
  (21001192597192, 21001192597195), (21147033898451, 21147033898454), (21293197769026, 21293197769029), (21439683410033, 21439683410036),
  (21586490028278, 21586490028281), (21733616836189, 21733616836192), (21881063051749, 21881063051752), (22028827898437, 22028827898440),
  (22176910605158, 22176910605161), (22325310406184, 22325310406187), (22474026541092, 22474026541095), (22623058254704, 22623058254707),
  (22772404797026, 22772404797029), (22922065423191, 22922065423194), (23072039393399, 23072039393402), (23222325972863, 23222325972866),
  (23372924431751, 23372924431754), (23523834045134, 23523834045137), (23675054092926, 23675054092929), (23826583859836, 23826583859839),
  (23978422635315, 23978422635318), (24130569713501, 24130569713504), (24283024393171, 24283024393174), (24435785977690, 24435785977693),
  (24588853774960, 24588853774963), (24742227097374, 24742227097377), (24895905261766, 24895905261769), (25049887589365, 25049887589368),
  (25204173405748, 25204173405751), (25358762040794, 25358762040797), (25513652828638, 25513652828641), (25668845107628, 25668845107631),
  (25824338220281, 25824338220284), (25980131513238, 25980131513241), (26136224337224, 26136224337227), (26292616047002, 26292616047005),
  (26449306001338, 26449306001341), (26606293562952, 26606293562955), (26763578098485, 26763578098488), (26921158978455, 26921158978458),
  (27079035577221, 27079035577224), (27237207272939, 27237207272942), (27395673447532, 27395673447535), (27554433486645, 27554433486648),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25D8N128[i.val]!⟩

private theorem supportGridValid310SharedP25D8N128 : supportGrid310SharedP25D8N128.Valid (25/17:ℚ) (25/17:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal
end

section


open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[620258737375767422492414649032063002443972114359197546668089070932886135457833170084693520461141836585221730143513983827050358593580791640390802502960070865227477252277961578439337262365478031698544529391884304242894628464421566510915730791847049087089868284047528871009684509723143168312798354206300794426651007859029973409477009546458540633822051893206393976687947732624120834277586672107967457281956445982898696,
  1158103783245681726089346465790774708820852166563853574952810106094600850252558529325516827596063847341994906983501382327350926260847805243994338797019026288774241200796810152638030534398282441393406008555021963087576601017673593223787830462396376350887856146071346666881014961170945670033432528749089130401250390228537024856122965405121153974698008298956064410887723769201249150106003727240545367350327926991685563,
  705907145995499942790010980657845326130145186481084340682038694492705425506078522267629011983832096320717023596350239432453600823404572400181857471038139742884203090763872835242903751769456204668095033822444033527012250432900474958482922892070890672125292099414345378671817016413979069820517394547008977134586956763757989213228856611482588143413955811445854893796881511531018240857689035769557756886038753530315812,
  696008537182052124467831306312574002422936987403477065779764099918336188651978206159819298673096260612938110007081870173056760729449937670208859383384147239374752570144316584807337502478860723610953014690108229028682783736752988435814065633053835529576808233174007578566464448877201124017884112314512383275298326594427267784971587170428977571159732245727681950884358924058217661275039462253834801038309696754643999,
  638658816342427644962457309537966283835016108308763007499631695333494536157554525892078418018399273890693502589856152176316329370678878897836241743011734518298949486587451514024184587011912313645568243109777571359549938838344378957831324642951840126899757792550978158341871521114539493765526860782160562277872952950319878860112766773092114098532127517054631456874981151004067170680845244263145956795282433806810923,
  712940644748028183155188754160268882400591404227473612983499349622946322372294405503750408084607202861271546068301089001605643649491332603133316177966199155358550423477897411096340375171259755667949470826636970590092339254841238019950935599745423174593900907415810934640855300756017930957329832542209793008299401360314803268545712014928010903371844173936853346948487314444320695548585257427429930003017140328103588,
  611699166669606021857335473404315925182467952929764966951411002116009825251564193123277981710156300106024791191653422864001658466387605176700620042948858745410404789599414867526098981804996049250778897677632326155446753775416594694550318516848501328630640738582255163422523916930424125178328375312451485468594010154321299980953751777297584916193382252129813625008345714814554149660734316376279251662015056997234639,
  1197307697426025669392830580063663599656781048704500290914768372483739183491181919768196141533565421501339803951647677114889117530356428059408394469166068563232031841439262473067896658145884126832676366401086852804315854379451094725971091017961629073199724065459851773749061028863760508193257091066775341690662572303455346433591962052586652720457920778779752750983556838185141244711187772082993008387426289632318444,
  598621285403926335747336707361484036152462342247755062509686248184887110913938636645954409371188628108213843876865193202830930204872844183170851602886722965760652220689433591533407764547078569949020722688563827902575954155660875789408738579652353318725279451821537906226044149959911437497773302989162576092008541770603258228322679346716933755769735327227743187237361857318467480254455386696247098532847085707297853,
  1025898426592616195148126238545560013660739851575695509636987227426436650789689125624495233126326354915783004411348404767396163589316537936435603432455892419355267156813844584046127363126076829235878719187431280768964554635433033677190610614641627197576784395566767226469642303847491740103368179402854676506119179061290345428034465434913741431386782772975205614160397174522532872927284445578272822274650688288158501,
  563130762976854510036283467836202128105158205746442473705244551415545937922244553161915125600563388668137018633421630102795102564719756004885595061762643484485057130516873607622632586005745020926371592553417025746089126468827377515994463108169290029010160431217180006821727588611614487620834885795576387964926792617459449527414913386398038719250965639533448740623922894969592303269417719888649036689193834715192552,
  1228749925249712816825333535141488541279957453304374539764403436131110038334352991824280387286603860706017543862547496873535774314075878812735623180037316980859522995112106480779142234371510011250832284415423188329965064274033817848172477130663201925710768878058812860308728537685450950405263299394044006988544576336993756527753802665826383664132264943137611269077262760881022843570563072362747141553328216125016694,
  1200551977418117418296189883250183914856117552992808596929558289962940509370131724256270215754555618949843795533373673562659262218714748359328596278188082453753841231665731737381173094420331935000814674665649447440636923499137281947009258997297916000089471049486512346644049470040969999092509365724123137992202153247943964757337225581231949339454355863316874406493925642816043545426561575581186551621091144328226475,
  682988849598461465074732682070456764950042739316201362678535494643258892504647769668313350935838827570424033152690159054033515875382255189066430854443269035632356141147130492129366252999826691362599565647027594768783532062695836779221796137181113423619283911829795643483226135496580443862882625511212610342816016470500638087845106538203438008286757225710030837978319377939314542386398451339037346113136756492923318,
  673492183768411827983219735932630478688542361015294887022433343674916036220371850946934818786901690498007684201634343305748625368486815882363057786465171451687871453891991765354600915547589198275415903754273782684483778536468066877092391002110864609831632435659936194331425914757271356992039912982527367858929685503264087143623325307896321000707726494334832068557373980628311516259095606918941122177090957189893299,
  618355278710715423144312406592691464098150553313431724140383659743837526080262789704330316831772365955859951558106535590744916347852703236933167781571036136464918593066518663886419893732468220774019588617945852989857475400862725590186969534767257973612932574209661161015115648711876657578135923591218975188897210358073003134702750883583240100253853270876020620400649504036276062846564432425788903061638257187451316,
  1073391142444370346242719610804724561706295197518924174704280663581630377383569033319626920240436757831440263131466513816184515181566084957784137789129956714675652301862117254611188553439931369444112078874609441584269003573716159028481397037479126679715834421657341073315855700029740615889250348241975179026612639189576660546220903562037184902434885856252674079409779341337354605878604948286063893686517440169806143,
  1179399556782458445411927204061867149170283727123500050700612505934969855453208479973552744135385355115547481413634258939396979296130094651728352949598615846609218603973064415165182247534117486489668208860284989256277315032323001052357779400869923285311318283449751336479348720858438764488605077202438021983399443247819499553593584530885137521579289440055927769284131977160417751192727638462223158891172983904240858,
  770799689061317760485071118629280131168672022803610023465591617409171680256087448258137689242987823400551341245739508742827184995475174540469992878875531956559311795159555975809896379491844449270395601171807444113457358795480528068339445036094951239170221292797593682202052091913258098632824818072625009120627460384991679050224198358797644259265535148553760759736389942248064548648086448012128277623550791552718368,
  989888588849001695906336258575891695786388097972963308895203243726440851188440404951496876166221348430945297755034075765313516437242884807345378229477381912550734459871849786137786734527811014838432227694441954013906636776997436593870586479307144215675232296838756181537447900416273516185823668244351498741481726436357659401257671188442168476888116514760752948198606582358914338928085156390657631960863974194885615,
  758708409318681310397387471274871458709614290471743956494251956814400335773067704285585479944664814034933248944378952139216801650247471376617475483756629103098144482966763446982993439341489397671248333393747800216200012376306077939081239609215035972620547954648524867346038052695448367426034957447179907796328641792054356812358678771908720633430441381415890996829776160464311492603265603959552157712454847922442329,
  639519034464978178969289144835408873076545615267658184968895591991210935255256295477047177699486709283262036232812679987751862804371373680016114666862298026224612495641912506855408339756740869324876248107883466007545961919635179397652575482442602921457049802906444253150663567196116145915214004794024940957744385888777281397970059056386281226375836238960020090538736569572654822327145752672984675960172043712006267,
  767763843075024817132374947220427241936401818563166579498746521998846751826683987534372933855751532453305363388111370536630556703484931034050152903254134426319793741948601897953999230060570929786515441060874063939629501260262083412608573925205357810938504974316434197786051088513395000202389822661423929051708292811671540629966218857003221247952780239453306348339960688518296182508350934033222685607496143998742988,
  841611774288469640461441893842485504906060574173705365075642666950878857033532393194844599318887069273736448065575995735889272907214811837848649432960537142786628371612080373453338463897322972070449862669270924076569473852261182141350320962347013510814461705462868570136391899117036346511358032723840977659926174926070697744902760608452286645437521516511025747889437622734430644440396483090326935775096101267988176,
  1188255225921372091661971351490107971935556083075596185022299429737906057547202619858660830399842933976367237674021967086953350640583370195144206671300875969658105728195383717223703480474632347419039814545128006906458767623462379192085561794455773832398325439879608229553125182427894017277650636378844599906223754483845884178387179689242496360420062999512703052190008080861693877944593756273309998383487986888224706,
  631969884760906339175615965201478478059576624124441672191990130466613838547500849713012700567759420938030029314940703961189439871817553429721438694865847908372250334249675365619740958584435765530862688037632506532667204540881005212190479689298400854490854077708144316922344617087506205521793780854924886040795042085321284073230444475165644868589864078158069704215721344294129785045441697458685046392611864786291051,
  1137443054135822464595779364016432822674222216243513501826085859506260111168043203197132588367641100614611973826590722758443455161095204531602116223910948716889440111606492607396553280943258716903009266792113869124164880011328345722809604015147489591558155225876124944290706220642068264004767389110650649964495209293921885245750071085155756417771228903772531499520593922195610554503806509649296389940028282071999246,
  636263812836930726589315853616228371549029481946069231774402733591502236637122488726790422346927721893413182501685069230899867801183220271233326750582934234959093521674787994305514105515191989429452735732641284139725964383802795712478033876674968846404465397447671494611935077774179067721516529455291674612930749367815715039025463330346499373583327173566346555700257957866595936741876166882402562899969445312722719,
  772230294005188874848016858548093871849578142787819626579180909623486428775424262897568431332041342276022821726341284217946209054033900428722299717106062114248411283384648111764843718714965253021191946129918289301485599779863594250875419635407712080761016569929408320069121538239348487602578075479514486981053752760737374733997783149198104458731687337798128334382795019907618946313839968265122755525488448581284325,
  862703844906455066948640579628293821108940860205394754731167299501652514496586799451047317973580493617559643931381440517140255238002803162638549835747771864097188103586658392366634522166809728930530033253129172726130429524704441473924795894338870196917357995233995589154610138865791366428720840399512906000969339110307992022678973292250878702707950445830552878303605880962431674054775029907523416758500218726095571,
  762265731643276358858846403400389807153946541208763678439785090873871466101795831858751586080630276024504511285185486954424312002277747948636959436756782617394133400778386684601731904154865894745569281992571254358331753756446170324509743228614168623177347858546982544351706280480626382184543280497506421312817168201065590830536160471204226302351648161618747902566370670314542266043145488770906903180767044455879481,
  750821880939450461735733142696001472234000906261824128190348623766266995373060547194302195609862083251284792255481477941458617006922295664606603726551881567905852500533952456073150707936534977293430925557747075805471260562328366381705495103921141597153211803302195274269796011321473218115553490164274683892061016561084543656914786914647312407739948395461914862584368048582464443092221514933463896565926635536736285,
  637780203560126272605801413569815739426604835338929709636198978384340636622842583285913608535741409792933121820562009961745682582196405222951955211894608706785983428960942375512195808172070771322040022083046490876645525165762171290792825692251890728313720026623028444043858298551962812030614109527914836183684001180218444260487342676372306645640826621125205073554108991920256537149525719383416713115434531010985593,
  793889863810382232182953767253142318867310776205631266190397405496459957438695755577686754009128907433757054907359641918264849279750809098111212236375075177340550671183539581289753200357543638279242573505743508293485392907716649223841514352321543369970820309644968850455498520414872936159937020182191103239511701317624720844653597437386685436556469768213187969192388833112307315817267379138605173662286955620488318,
  785037211380838749324699740527745329412459703021471159291917096602654921239171466937461555209143321977309917932732864674871896651137686933550148786981375053414395836134328831779353352071776525374657637099269699383789385336266233728387231198825978340337058306914506791457822004610013240858201649837719380999279323068926832934897698678518720290097283151903481695065297153456734480051016546479354025239496108841347226,
  1142912173042088785104701439877498808249021831188208524704137952686109410961503977629395427713909361440347575856530374632305945843437917141059321255400142860205184323330701207374845196595393402359182383102728590168882757525086720817806091226263876966312326615078893137872044984258359944138516486330781939525607107462527966220084477309322590382288996824499921039709177516419426899544718761959446044798115886242598315,
  5722423629815177476094414280198537933183892740444680271119875288252574662319211836283987097586669939185620118774986405737900702816191179155811652168982952614545142011990550922239201473980234003566589058931284812770798036676181749806165837702593792024741471002]

private def model : ClippedChartReplay 128 586 41 4 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(563687700909/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(-5680635331/62500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7405079402681/10000000000000:ℚ),(1272337765939/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432649032099/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2138239963299/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7198023049541/10000000000000:ℚ),(82756365889/156250000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8504581395797/10000000000000:ℚ),(799605064139/2500000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8668789847433/10000000000000:ℚ),(75855295123/250000000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807740894969/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8247016629711/10000000000000:ℚ),(2123706918363/5000000000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70114812847/80000000000:ℚ),(799605064139/2500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443753972301/5000000000000:ℚ),(75855295123/250000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498755287857/625000000000:ℚ),(2123706918363/5000000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4129266604647/5000000000000:ℚ),(2030890717169/5000000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(189455724851/250000000000:ℚ),(2030890717169/5000000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(8604629107/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575641617783/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3523422575801/5000000000000:ℚ),(574145659597/1250000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5760797527981/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(19394451877/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(160411639279/250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(-53587636027/200000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 586 41 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 495503539326961150276750304057708101568234970143990172178869634485339910296584235961818413260661973256366312927575739090080817161455325506704949445839023850130523968998415130846942041404877986235045539877721134649431516451838500296854740305596672 (-2437280474975152410338211/643250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 619781419294485493487884129974970491284710549402493981668224688475854034213362942994130142540072744622964967889170416059091074449552171489977420010332137300630712304761301066825892552228142397850211079467152418932210890039782019235761361085513986 (-1210796262336362936430771/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 14 12857188665604804608071300103978536806875218903789355884852059432291955081739227773457520627753305832638491708031952548032415259117232255354261128170903306003801926990215851587409266059385944431253445336322344476801 (-2436770598559432774300287/643250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 380431504457312411530182252320914876020470578915620513255586043778215330703766801280761145210350134394918157903728315189308572869966741988337886653437022473651822812474256358533790835632275767650902781678370585978347360726941337734786867767501057 (-4873810710067028058867879/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 526886679489967018619785153521380969473145604111579911377638834902742772707551899226550112265272204170607546133237042992755492550779288564438779644893712787387614576436917855224341895705311384800375215601863337600014910498836535365690770762989698 (-1212025005772997267754393/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 351884354182790070869437017987367832273908272211797318846986787322165312127752857577682038893859737799319311512212625361380188853062060242780734977830561904839172889087923463842911498967081670290781503816632026344072949927580764819803227291050245 (-969934587361033669484289/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 367171246114931941863737470793347741781995021559306807791630884852455761409750003973304090600674903300871125169244171945309120732505607278583133616004237819149129631385598402218176179139012967549141110875175885396042678281782805400588600915566857 (-242320324620469494253473/64325000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 11 1267963688720531543825360913709354376098241968970679879195854574522394508241684210047637421873523756315017901575084748706124824232186264277258150199695791493182197223681 (-2429878161700956500710941/643250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3105971698608155741685544293189120040054843984707628357875052554728988064324003557507996748809474808137638798469210363702574374649649937642996919434738283742889144948887374586814676206650523684210048026337713493263870666314060582948356990367940737 (-4814475036925993676302923/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2672222204478557998027646417549473500874396743465986982977623939401724445918725294367703927099009768925177440058551419893951473033996957852602693291802421345615553955706057929477686826366289938199015810107469628800270781166477600579347752603767043 (-2438550681345309777248487/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3198383736680369533778163694720846050082887611556465072240221691600149103511534361117411761790194310326242279201525391016514533701967522631217482053335938471745721728113969079679094206947488639482776047727642355364175961851939018992958500913418369 (-4826411349851552300337303/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2507146989846056168283075634423959656102377058295100866850243706789140225565201878134744867895204612476115845756466771959920281088489219318203132092474408622515789986124196780645236783270735617437731461961241745176912603228809369964170779196866690 (-4866502653785997861052311/1286500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1826919108793496478979384100493089514120213605543600573544605520287975190958301348804059843547437482628622994630995257808519630345410208746022950488147385984858049736926593405508186636488260662163473305443310533087438311807944968512141393137651969 (-1215034736549108481451503/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2608970122835406825665387477547645989047723313241890448821291672395265749563535636172786089133072580066671332124574551309577903850476065119509258977837939967328367303726106280254966820534313764136636687798426752123412235819409011755274576698249346 (-2396386370455447401349899/643250000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1561595089798020197330090921990890689753957291232491855962795682203753747148865500161560108690339609934171427237028321702531427855042875782595220456582760298877727589806758043071317885433368179503789046581734859682574368162181904805587116499681409 (-4828141445240017891724841/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1121521504917462778126086891486153696315327651334475083535284564027774980398391904086902902695468130942673862255305569598669613057186402509735491630057658168345094616295121132133377468156650036257062560079398086298804321976367069773521047801626883 (-2429981269316218764808617/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2399973009696701894332719844393113642740918162203161648372765734904412307948615952503836764978506170869872193937610913451462989687886062731702366905973994456386679183067399223880992446506384954316644826495730422055965684914272898007833265693413633 (-194460717694237889025957/51460000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2110517185999319539754557247813067955951191866783775306485923194627073523613802546917769987384509786565955563924038335702092114573483259747092727985153173650821713976993233072988669836224103811289217335117087291997662465287650893296172712296935554 (-4840964456779715269605669/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1599001843311603148958545135811555200478421110917487125759640622075602042911715918151399266150362967264896206583986447252553333373869638697471612591432519663520868147752397201555328553379057212590632454588381671916442717169250966712362298628227202 (-970616589102907711361709/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2324352256172255661846209680884967294376246079957154832594655412011844716051549577177313122861494102335483399001902346429872923986565398703587496095655382622820704673192796497549385286161128267626356160838567019690904458437180240082764650449653889 (-4832729455513170818028507/1286500000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3069459006014137520890840384832728569268663426764863828174024213775000523376158234123229805603694799456408046631822928233161029029249754356079270276291470799521093960252180939279750732329239516495079148603538927944442143928733458899955047524331648 (-963305529301460269822467/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2626096527202287814953715016212207582845760553807318319212177816200006530997653234705266905839075786655129491229794155997054328174426437308782939747868918920468213622366356877407181280329784060618241245089394886195283606846611909546442806037205259 (-4877130190667497842100131/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3190490292266928117990465056661774030142227210803939134077329692871542287734036051556932950940941075489915165681954634177813506484647216052532167632376044381204456033524206642981996927299312686778783321100320928423630850081276115199175222720471308 (-1209069498039649431052491/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2509424898182826368101285913656767068427715421624177086618157114961146464897016921582034033466888296979614410944739390575495626633284667506551858046930447750853538995734082068639494207525808416603964002812866569548844806720858281560723110905139470 (-4857008831323665063282999/1286500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1624439771387480798939634107890372121187302900783109178775837835418087292843159084781079475789844117878405188870350462906559107585597199085050553059959550896419707727162129143067378376582631475347840304468566987890489993708653642551158200971796752 (-486475851259409636206017/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2367388897621699303303010753954738616829519269080591832996222635606290687652168186879828756924107794378807784316032347025083019693910540200382717100545102235686590995702177096711748060445912581666742668394474652223862089476670768417255819682259075 (-2396517692488268218180851/643250000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1474966277946692851586919058052362238158981226742892981174688225456992204087201244386980592318660452814226241904315310380226951848284554006812194767508489789506728106833242075476141217176403320438089450678263360626013641185559696850420944403398931 (-1206283240925472925332507/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1183234707807844864181504172680348663863260876945033125034176728180042361885687197172646509414505966680903846886004508310158193385330998499593849429077821840357587568316523529208844882937513994055550561447891118045726827814961364215663596601741587 (-4859988271972970690076519/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2375187296782540653018850064610430114055516900494048350789920529039263048178429227468576423463384627027219393841184402967576019855940754748528312034465419263964938973262281533038384473103154086766040902570240283574825275183657192674856225700806787 (-974729929346042700016749/257300000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2084894949837008300151142917894849887434348784114613726007666315813326129980981287289867257415877225655276263395052734537172617139910640546435890038460013380662054291321696346667334505244165291638011912313074977562748959573158422285321316109762691 (-4841349324223754963910627/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 890959199601020779761012678952063448217958681248944806661130599199660239867313089290261583008186742924759553767485861972231509894694300822076398814947877818054482389160403297339068163609152640799866575535570822684092917898787999647582720142233875 (-4858387451216687739725841/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2363712868149329598110568481372307884498511263142559173803620886300338115927827887748911816414691565818984307683964126139269112067198803076967429564934734775328689788631551006964797796478632806429892949201999416382539373619750952619295831812436097 (-4837560619443604821328251/1286500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 631698124822502778898467821025728764017563385194921905187380063166012323219219160984375787799614134059931098581680819662656341473227356223503801361649944582173476509248683684769215233136384161314873411807235917909094339056136892410964786913263883 (-973798471373647169351697/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 308936116018444418558496051048823679213727733844424055913270480888391194448186542964666748215478145227478092936671856839022046538660797294746300254765571456171142929546991932371055900308868235228085081933088462553827916863989742728408576849576203 (-608439691947036505128621/160812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2942899076247754517253548591780286921099907510333953420560513145470600692826953690179380279912054607563555808405184747793313498552455558020177999284472308515897839051099693215954049578263938511708178650106953485692327988866097958926417902079725836 (-4877688468669320241662397/1286500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 202341732186123183809916810192729781608637082213438895634959071991531781910318638054422961798390512661014373450114854891973208585473220647715381212403060053450468070041586154764731227580201302163780797864870760600192836113561497389180064640311426 (-969336774388397737423359/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1608005720503570005852567368404099434278580607006539334921182764870333213293770322722413849190609190855763048851438841830992548320030488698534725713095961113564789326932377351734191485328695106715834988776752601269595129933329732771524203031449873 (-2417639018760393000239769/643250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 62649851261330524378788286005990807238446168942799558701274161371986475466787956105536781601341991605141532862236196945118989610281759191578672779966902621540311161631587701887369118410909689126897412974941049781971117485163253527886379337347203 (-4848773612837944421650533/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1390955443168211986624672093454632729485423801492004145314509987110502124346667388052971137469430945506771114449342998731822601289763379591764384164412974831820245405764278795924409105391350885867432163095710736197918208170492415716826514053730580 (-973364289798781863486909/257300000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 549163734302277264721269178350667014937543693719433513228643712513424845366026435616504922386212367146749434830617493433463173856100546470313410476969145120879200769641776832847666106696748663984520642991181984638326234821253414822780196260106500 (-2437614811736769671497791/643250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2921308696687374002010772438366922507311431531759175820244095691584820844105095266218950549877414691213603752025919173212130406964652725888698041665904256389807362503772717126786071977608834610607619349234965996638145345351737692538735154692403467 (-2438854076360835222908337/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 6854326810766037665581054652031148392206822851204316465752425677584235420952516902262555004055952347564240935384846154057733664541275742075681558374728568147041391724513508432963850508 (-486782794535179512084777/128650000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1179887234327881895880540607244107436718081376378650790761968302294705721632084449157514208298314954739318927708367407713524710804348733999275515584207798206736170834078948129420187879707855770502990280843230716127550685368640087108947013401796736 (-4872595920121547930461113/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 976495205420696875054162761817192662811283282023712083826505237257250531412216551913392686424075705702834778598006090978496869333177912710306528376140749749027592982056948886032126082 (-2411040788921224493199723/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1199251773367318147776525349380420562385449966464920446298878718535299715678784459824196975295193159091276768373056122513153388715101586800769162996324265171850038029577322566559501892011184085463377002759372576494689827114171552704426791290052891 (-4869192484389453692976291/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 894929637538761369486763708397721068378992887404618910518962882568468783199928971794624930284030206009519673987389395597166153110055907289059746719536285562271099695632158853700611219234187966148804370643303600916590015411509709802147295616979204 (-2431881281005284616453953/643250000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 826778831370473910362400650356963368347198712783086147535386602539263299508487210063721799269831979920441758830448003264023730469200096326691188439155433452848987520750619384555826483743842725898595441347771916751554220414739669051239276538441858 (-971504574170683398777669/257300000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3252687942034017280180716693830206258589388411419907093637277418675188105221769760268049903729317320906030569512769850966550953057761269478403769850376116245296456490346346022754476917569151015712909739273550031243250438141883581424977524115018013 (-2409832753208755130261133/643250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1731280923847681421548788532225137388872043267679506858455387691415644146534349890220494133304813954704194865708235485386771833706415073650944783830513137208555794194673984907084708925690262385992568585430460594136983335520938887206929886081646879 (-4859889616173073727076909/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3169261027363178608620570822766388660551052661395673494079744710957349629428243893667589929811532360434529618453203319323544318189738966598542433925357082028452917203122780329711694353565428406059174387185974086660035064849895377266082339164545312 (-4836941351047089558629811/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3285990871274270872635061941577888754281832569462723312025805844836996137358833832785299390537393908868893355801477940933164724512753120255254300339000977456400962815033188107792347756833746806092889614178360546362351986403767840752450710795456802 (-4869012125976761336429169/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2271747665184913081198753050876246330848237665556795711853535663384362750587224745169394477972423105632313441931006486471851710720957945241614749787622200942664089290957155615622883094511662649909683349634819194369186164356741533155191591031165206 (-486492344227696665908409/128650000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 388544211939096893143250829677533985046625226675074232411219140269166925232928199475548420849797993565522186938940618183998613677663874359100067123940017829615086401969460492130374020492871850787772302312635181779430887070515166705176073349308546 (-4856969091442119370487913/1286500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2247487136548134441350764034507336922191926281889649098171231885580973726881981367021324693848330456719842352484636841140592998269464201233007643426378743990004582522881351831944764516550413501598163367280474217184398266824880153503712401564934429 (-486969744210088532041383/128650000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 596580063075280247118362756709749003192446278955905323358332219696559318754734162378123296948804452680798607428730711445801876837892698866561700470415921714639678910881191734654161709187712394968041741423111872046124146215578119893883808734064927 (-609203905128711605748717/160812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1968309848723585410819338022727184585541811476864916942428194803370828530456630129350968803312286622755657422420173628409659155436719865614619394782369465076860186616044313239808090550977834421141332538574795850525935388819982530040903899675210016 (-975263860427532491378907/257300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 998058893902083637725727941572185096491556785274387240779685530482067841966778780333111911757598228809814720659031282301158582235884395350642801632240948600915399020631613107989113286052209583353002478621062835926409393552354156537792939583041826 (-97455157686925117129251/25730000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1059008843562282975727666062079680815764913555929713104331127043609088493895645689650319935370736003783819867506014661242381471249412818151879936164987536482829846752386828237573317495171010179229689300320204319089713447691879048659242690569093407 (-2429126947732884699025101/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1958750364438385434276952403840654559225974450860776060934840466659280190047554734445419521747318164552715231310872461058283079783410178935754012757200264806787417270969160387260439809406256370681457153837355114531375792097582326479827423122493728 (-4865679563268159365044389/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1450001883083274965858862566006154976253621968389686126435781918850651148692111101132146703776558762734584376231028077358910195443775735468560652864651025128404136476450052601390144095923380028857356555617551333237798121462465747456669378888487197 (-4780749203075379065961111/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1724678417447218520740072553371378612302924427626971926407222192990782996346119868086129434078572140802502205518277927491739615794379039576384226119319762620503744698528034975428411469165009867365718252426107853209644382409280091328014384700342562 (-1217858361811027037068791/321625000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2571642916650253587552783700297569769276208415133100948451740005449326089780693223925777541868110303019132594745494273606924124729337101552502987788902107226779866878956853774386388745091840789259524639577885213161883456341237505387254017219485826 (-1210776031347572046205599/321625000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 737333460641469961664148620909928160143483313923452128723277764777085478653130965855107092036929894963100057990758412091749734790279125371662397774607122841279616743453928029529083227294014078401085984604801306340908053206828796593329718919893279 (-2432451847548702982925733/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2291872826714462526632641475495883151740699867686667767756192165432294330434012757809886997782174605465329537433664005010338345465557255838909512441292908044363979988754223989779318317638967795083485513448567651482108920635895213706448187917041952 (-2437156779377805548386239/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 738083820640620320490973446323784208075345747881051214064318095724115608470250514552434755275173511413266627682079130535422919728697550466186901641172849243049748465096711023919219321348133697103688891454432844402363906589641694795827629091975453 (-242528285463621543535653/64325000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1531735148135093700167169824369327433923316557728877203020176157764877384780580227225907135867040592133667277591759315931781574319504724593063519621889729567597196248020332020696698361778497341807900749295001244202932218016354330971477945848910111 (-1211398683017162893457121/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 321048173531800290356526916040018705287407405835435203747512077734352360648337418727525017828095575344892146482959715468744578658496153204706006105136752837082974727563081045458672836656376179161221981391171697000066842369770830292242695867293984 (-4860741863945234295194769/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 608774038187820902661624304899730157598620088355993469721882787524289996618921008854360433951408808383314423344416726332366605992310187371594487334167875243704071536022606075740393744756905998382307728395498621465590244243625521004946983357403421 (-1205202040993595916309993/321625000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 628285690295682645585387040302231664036037242002006077002451158923446695754460114646610035121661044456087354288197911228324520626971957558313465222424380138463380959042252315025171187255429078229441413765196097705675065597061891503634728254984482 (-4872798731754366319403937/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 956837228678020554341227653975979880868544932236391700966813150490479386684971119480596435436841020085582184607762898297025605831802722806406635178050825440914326645017193907248053624300994859362544526757729006319936939945180436850753632343470370 (-4876878945234864254407113/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1355276252378303229056368607788432314108697077351431591389989450606702400555546641727405736041433365695376062306418473401563697124399968881577121979687396902646270005215347758749216882187376863759475074198685215196783811283839415497786285602263330 (-1202174919498995730055569/321625000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 949105535708439453123649193374418042355273597004288234900183519809390630018956140630234374696488612231356746674416605583486681895085281900898503621893258381300100541434752430321198244589133293222716334131929175445008323144185043860727789103345794 (-2395406238937126020849063/643250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 595848300585134475460878227401122129806677272664145509793207484898968504269964986107764603210338141643319274990247287074705084868579433329694111863705229039597434477571192384089125572311083648136038588125923935411890702283845553568471844557992223 (-4835817499410535468452657/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1118868963566676807498627242587497314518437249302116195641648834497971430059225871361623946571916850535243468530195163448434868400199068614856003365071315405214433720614843725495431596505810077426080452492804274066551765411889974174532015604805761 (-487582248985291032932283/128650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1095998924314605287872603390416681958274725785312372409017774654260561529631247002520451058352676242552891900095654583389967434421755914440361795842586164622597960423498630474057718400611699075308941704780141850245309540133740273280946109378834717 (-2431375670325903335837007/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 699924388950994045598217463142724516138605701366276071558935604918895785639543250580526932471500667370569606158649999437992175605568363602198667646630419005309958028314729141911611168174155798721264987476883718099677985357363828189940994680377634 (-4869561363260821524876381/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 89201936826921464882578462742563890139713135040176225929711875404213154755910804345493552444385316722910152620569100841174206771126160063852058826227289206361470565447776724830689332790481188678718960600686780611934821987201186248640008751567126 (-4869981849498497449051821/1286500000000000000000000:ℚ) true)))))))
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 923402449871129357318062411311414794106983885287368026552854380879005862045653680380948061677938291771620348482634438290294458555911925414238441113053401791241201998237837178290910068789015267398557051571934049044371918909369344078704512337056025 (-4856039685291745912485453/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2844908879445397719524849129330168681417220954129635428276218925327009382393304457384215578938272971674734966423745457304393262150169800723624267964495891838219648053983425205858156888952694857131487913363876819256351930146937909159444309844664449 (-4796114180476470977047779/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1885932911903542623718693709468963861547260982597742230619310704854788404490030438695242544567620934900731510891366238774677417470318663691545019317029477672725911179454076639291800563980642859111576549592007237452964659777907848102848510548308227 (-58585946023536850621869/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3210618527334380425520046054517949035280796090161165191377936744877256497469892407856149619073013062143104446429429974749163368801381606660459339063000662106780526910950528308535936846802301812000594457267030948322418832636833201806045953613402241 (-604092076768300601230797/160812500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3287264800641059059812041726703085439620952071576572652476328949793218945827643042402975813972992711085836094813591259359634635188410328690876215986583957521303691817640119893817358527230604806830825715520307540124960223386462250401310320816042113 (-974179937256887074079121/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2325335449690997204777512781719190548880412096229824535003667026584000690254913934855327557599662223146020545643427074961376577448334859533621431006938505546812626719457135256184742298948003176435450613531061890449353234364445979198512223145115778 (-2432438578798340203978029/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2837849770337870812944841091652142041131045041484712037761609209885516168652025229193423344974548036963043920762272718707556627740549630698162968487061004979567901279549226868156347158000341483633569751288403961879853720173643614558641972474187906 (-4858954135147928872228191/1286500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 376607085616878983326122529052377510387240547751560065471582842792894550853946649210683373308642591964501472556050139300725969926675817814293434453953360664165382280205448137030442080503445131612512860314638181588211114974432685982827241879773465 (-2428118527728188558012439/643250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2310228776477062487428310664626617995008775012931230344596433925062146170643181903261262574849121027146376666364770275241462789405123707816121980846663400010965120623004832571168591821001402101189984431001740110659812185507588653415644004483633281 (-2436175297595215326541641/643250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 479280833244254925657336072258340524326011359773817506967489245057453608103517184487750689600560569172437462294048816558772399227267634327169353727486103507184058103691121082138925737045793974081618898152342421828917658168448723386288408603349250 (-4873617202340820081920421/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1730163823054723092873305529222819201946536428408602656569073703109511452927989871105956271705241456944661618996673166841989022957510805670989448768005115752089370516815793502878353714744745529774277505680905523664364060366518682081401450921562371 (-4872401144013376781910051/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 820174241215500362293849445441287051743507251939315136749876748572389319605646677353243435601002778550295584948571545193200983142829710662191492975376282658834154486369994913185624251127108783485977443543824802216940435015497778954441000640741633 (-4876106055135749161472853/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 950687730508090817658881183742374433890213686486637188185751826469636118815924783092423678335201569515459673979779885841076954156231859600085281242083070829020487694837328441109123868626697901994709129788962898539921319494670005704060731159957634 (-1198825613550747483321267/321625000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1229824515354346890799313067653583274895906028749157593358684022664429944703725213761666561498493987030468110735485931287656294087740271466644019295486066919836992710108292550326446712185540031034851868362272664545443734602711723728429595762761985 (-121414568796440435828481/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2198368354293305820630173726891364486928515933165450483934435566450325234955825569868067145310341099249586693529058640033095776240386579510318565567469437799669537694189935001803653966380704071248698089381767995053612034653873975513087156347576450 (-157074217291345745258619/41500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1437891023728762397184761816187398174460172011105177551859654870953942150217783944393382728929750816897139402511533863598115233758247062475922798699455733055183085088066033318671054794249798090544856203991546215514715437852151320063149517303271552 (-957408800861236369092513/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1835298849415773253860335435617143490039731407270571805422013550157121732956574596191200899661983400344509382544069879046878215054344043973584070373195999944631193599479171500976706282264340397409252463112506126999966029872706665647166498977841282 (-4866310197456814309748841/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 457796803304693158803672236490970044389948837277513402415439692159277379089556812941262351563148441391384764733884867851032134734940827898693574177978928655779434192848611753194195463047701567516395522977320795706551695567965371123435471948550274 (-4664055803367848279590521/1286500000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1734458649475851157904940920052815245458484915912614419007526953515113043316980346504089447174494718494317727474911056994345283380451543301221917090176094620522079384024974055546822308308698500264310012212114036987046845685532693656603184603222286 (-1216156857581675069881347/321625000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 983946718575109128691260769821857974219982552703807629272645491815202271990067621201623116026528982793914980655430636379988525275527855347960309452187718986982673320424444123917550055435201992385372079166161494383930235022446911842370732120805643 (-4878135837987955330998261/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2129702053306107586494990767926076279131286653357360727126728279010585458856325715389417139591355487583018689556518059921730510382795818723257624991774090612063868243502833663046239453084949451584926934679496935871995065894762230680020243565138200 (-487726925174652910390761/128650000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1469645358710842590336972765218148701731726368536377106974687568336028234401345173505341810922310350608549954345825788050336223756538604860336081373783868510407500159886658582981230631820040625838689511570083021819262657058179020951614492627587340 (-301841753846207522371851/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 312803981140417309646649973610062761827935789895691489595116789039571522829947631417632186428257381801257289086146014622775576718676301506066189561767997293088086967323859846736212477004433894491524187944964605287190194567763603448603762799759489 (-4871368687258714284897519/1286500000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 570536543844853953125529246274153543738935927053028112718119552028476755585498107281515044212470374708498692043659151478191946233186861881979922909504156398759979528911009681824733438932625383207206331681752254710221364231797920479626540719968549 (-4872723175823857142857317/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 938914283102655405664267940286042821939983553473501999841302923144987018919363844639366366834991038380744796816111563852209396407483788180264877560219571357841353942336525118312807291399948715494254895170645624728851378260786876202828108460208411 (-4876681052081919746197479/1286500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 969030760992727753172323791712170711881381023594718402711693411378640241290918176816777789390272990036249879647755620271350351988880845782434186697805599450198768163122315208114332047449154373469267755989787798666958445436759536488840262988193920 (-2421856552785478137458781/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1100805208280280051391027178401550423488644281136844881372293225330898679506203925309176129510358031816835174421953722324192076362249894135958839407347843058585471989452362977313180487073472243444956041740499380591998372286617580471720107060904203 (-608914349609762347321581/160812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 915905465800199334189357904088646379939740676705823603382311439242597952897179183154358616794546627339874947723522640880341900317483224691789626728857939839022667572102586380214502285404001414948945058018108941056052895964143020170559652600676481 (-4848759466236286767373293/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 426796188375910223933438374502265143146724256389919582178549771507816907296588366364261460722079886628787893146075906454768298883911264411367039733243082804504429622830077190413091078950537480863853040819122547989700387217125710242095500940763396 (-4870813415563908888243063/1286500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 41432437711358357844426327995000886319149664935997949318956023024553875772762267907892110623002792624491067996486667398942687362862959763126016089801702105831513783229296918314358303363855753146272119535996959241730677613660445928915989765980288 (-1217393150023468382749917/321625000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 757830806773486197524699855537165691557075357751150718294886619612364327511170091365472241623933294375777530884073181212837031055827055862813871098293055536333399902638313265652743638306156995189934183519094657211634195610985966500784793825726742 (-15707900454622180216581/4150000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 12 5409167856252381350297542499574058958237009157228739089441747659180287551993923625028435563987955211806358650721209388522272623519283823310504881916154368920392224550849084268107530370 (-304454281367411360776947/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 219924895541657202261739623356567107270877341596559805622353002377781035805829764879272810060099958307772143855435526474896315071161822821633934160619412274006186971727949550287142577045110358722634453756318110244537063863756545714780848871448706 (-4861668718074399250060017/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 346430960253949518832238792847660375349391289476012851291828114668015230175430243874470957162023037397743444632803755219198331803020004037630569589804368216312285417985096811747305434068849193655277622842185129845357674918674303725687239506206849 (-4860808332571697101669803/1286500000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤586) (j : Fin n) :
    Fin 586 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough448 : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough480 : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough512 : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough544 : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough576 : ∀ j : Fin 32,((model.core.support (supportIndex 544 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 544 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough586 : ∀ j : Fin 10,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 10,((model.core.support (supportIndex 576 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h224 : j.val<224
  · let offset : Fin 32 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough224 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 32 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h288 : j.val<288
  · let offset : Fin 32 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough288 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 32 := ⟨j.val-288,by omega⟩
    have atIndex : supportIndex 288 (by decide) offset=j := by
      apply Fin.ext
      change 288+(j.val-288)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h352 : j.val<352
  · let offset : Fin 32 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough352 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 32 := ⟨j.val-352,by omega⟩
    have atIndex : supportIndex 352 (by decide) offset=j := by
      apply Fin.ext
      change 352+(j.val-352)=j.val
      omega
    have valid := supportThrough384 offset
    rwa [atIndex] at valid
  by_cases h416 : j.val<416
  · let offset : Fin 32 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough416 offset
    rwa [atIndex] at valid
  by_cases h448 : j.val<448
  · let offset : Fin 32 := ⟨j.val-416,by omega⟩
    have atIndex : supportIndex 416 (by decide) offset=j := by
      apply Fin.ext
      change 416+(j.val-416)=j.val
      omega
    have valid := supportThrough448 offset
    rwa [atIndex] at valid
  by_cases h480 : j.val<480
  · let offset : Fin 32 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough480 offset
    rwa [atIndex] at valid
  by_cases h512 : j.val<512
  · let offset : Fin 32 := ⟨j.val-480,by omega⟩
    have atIndex : supportIndex 480 (by decide) offset=j := by
      apply Fin.ext
      change 480+(j.val-480)=j.val
      omega
    have valid := supportThrough512 offset
    rwa [atIndex] at valid
  by_cases h544 : j.val<544
  · let offset : Fin 32 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough544 offset
    rwa [atIndex] at valid
  by_cases h576 : j.val<576
  · let offset : Fin 32 := ⟨j.val-544,by omega⟩
    have atIndex : supportIndex 544 (by decide) offset=j := by
      apply Fin.ext
      change 544+(j.val-544)=j.val
      omega
    have valid := supportThrough576 offset
    rwa [atIndex] at valid
  by_cases h586 : j.val<586
  · let offset : Fin 10 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough586 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 586 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 495503539326961150276750304057708101568234970143990172178869634485339910296584235961818413260661973256366312927575739090080817161455325506704949445839023850130523968998415130846942041404877986235045539877721134649431516451838500296854740305596672 (-2437280474975152410338211/643250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 619781419294485493487884129974970491284710549402493981668224688475854034213362942994130142540072744622964967889170416059091074449552171489977420010332137300630712304761301066825892552228142397850211079467152418932210890039782019235761361085513986 (-1210796262336362936430771/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 14 12857188665604804608071300103978536806875218903789355884852059432291955081739227773457520627753305832638491708031952548032415259117232255354261128170903306003801926990215851587409266059385944431253445336322344476801 (-2436770598559432774300287/643250000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 586 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 380431504457312411530182252320914876020470578915620513255586043778215330703766801280761145210350134394918157903728315189308572869966741988337886653437022473651822812474256358533790835632275767650902781678370585978347360726941337734786867767501057 (-4873810710067028058867879/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 526886679489967018619785153521380969473145604111579911377638834902742772707551899226550112265272204170607546133237042992755492550779288564438779644893712787387614576436917855224341895705311384800375215601863337600014910498836535365690770762989698 (-1212025005772997267754393/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 351884354182790070869437017987367832273908272211797318846986787322165312127752857577682038893859737799319311512212625361380188853062060242780734977830561904839172889087923463842911498967081670290781503816632026344072949927580764819803227291050245 (-969934587361033669484289/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 367171246114931941863737470793347741781995021559306807791630884852455761409750003973304090600674903300871125169244171945309120732505607278583133616004237819149129631385598402218176179139012967549141110875175885396042678281782805400588600915566857 (-242320324620469494253473/64325000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 586 41 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 11 1267963688720531543825360913709354376098241968970679879195854574522394508241684210047637421873523756315017901575084748706124824232186264277258150199695791493182197223681 (-2429878161700956500710941/643250000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 586 41 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 586 41 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3105971698608155741685544293189120040054843984707628357875052554728988064324003557507996748809474808137638798469210363702574374649649937642996919434738283742889144948887374586814676206650523684210048026337713493263870666314060582948356990367940737 (-4814475036925993676302923/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2672222204478557998027646417549473500874396743465986982977623939401724445918725294367703927099009768925177440058551419893951473033996957852602693291802421345615553955706057929477686826366289938199015810107469628800270781166477600579347752603767043 (-2438550681345309777248487/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3198383736680369533778163694720846050082887611556465072240221691600149103511534361117411761790194310326242279201525391016514533701967522631217482053335938471745721728113969079679094206947488639482776047727642355364175961851939018992958500913418369 (-4826411349851552300337303/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2507146989846056168283075634423959656102377058295100866850243706789140225565201878134744867895204612476115845756466771959920281088489219318203132092474408622515789986124196780645236783270735617437731461961241745176912603228809369964170779196866690 (-4866502653785997861052311/1286500000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 586 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1826919108793496478979384100493089514120213605543600573544605520287975190958301348804059843547437482628622994630995257808519630345410208746022950488147385984858049736926593405508186636488260662163473305443310533087438311807944968512141393137651969 (-1215034736549108481451503/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2608970122835406825665387477547645989047723313241890448821291672395265749563535636172786089133072580066671332124574551309577903850476065119509258977837939967328367303726106280254966820534313764136636687798426752123412235819409011755274576698249346 (-2396386370455447401349899/643250000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 586 41 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1561595089798020197330090921990890689753957291232491855962795682203753747148865500161560108690339609934171427237028321702531427855042875782595220456582760298877727589806758043071317885433368179503789046581734859682574368162181904805587116499681409 (-4828141445240017891724841/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1121521504917462778126086891486153696315327651334475083535284564027774980398391904086902902695468130942673862255305569598669613057186402509735491630057658168345094616295121132133377468156650036257062560079398086298804321976367069773521047801626883 (-2429981269316218764808617/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2399973009696701894332719844393113642740918162203161648372765734904412307948615952503836764978506170869872193937610913451462989687886062731702366905973994456386679183067399223880992446506384954316644826495730422055965684914272898007833265693413633 (-194460717694237889025957/51460000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 586 41 4 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 586 41 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2110517185999319539754557247813067955951191866783775306485923194627073523613802546917769987384509786565955563924038335702092114573483259747092727985153173650821713976993233072988669836224103811289217335117087291997662465287650893296172712296935554 (-4840964456779715269605669/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1599001843311603148958545135811555200478421110917487125759640622075602042911715918151399266150362967264896206583986447252553333373869638697471612591432519663520868147752397201555328553379057212590632454588381671916442717169250966712362298628227202 (-970616589102907711361709/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2324352256172255661846209680884967294376246079957154832594655412011844716051549577177313122861494102335483399001902346429872923986565398703587496095655382622820704673192796497549385286161128267626356160838567019690904458437180240082764650449653889 (-4832729455513170818028507/1286500000000000000000000:ℚ) true)))

private theorem packedTree9OK : packedTree9.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 586 41 4 :=
  .split 2 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 586 41 4 :=
  .split 2 false packedTree5 packedTree10

private theorem packedTree11OK : packedTree11.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 586 41 4 :=
  .split 1 false packedTree4 packedTree11

private theorem packedTree12OK : packedTree12.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 586 41 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3069459006014137520890840384832728569268663426764863828174024213775000523376158234123229805603694799456408046631822928233161029029249754356079270276291470799521093960252180939279750732329239516495079148603538927944442143928733458899955047524331648 (-963305529301460269822467/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2626096527202287814953715016212207582845760553807318319212177816200006530997653234705266905839075786655129491229794155997054328174426437308782939747868918920468213622366356877407181280329784060618241245089394886195283606846611909546442806037205259 (-4877130190667497842100131/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3190490292266928117990465056661774030142227210803939134077329692871542287734036051556932950940941075489915165681954634177813506484647216052532167632376044381204456033524206642981996927299312686778783321100320928423630850081276115199175222720471308 (-1209069498039649431052491/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2509424898182826368101285913656767068427715421624177086618157114961146464897016921582034033466888296979614410944739390575495626633284667506551858046930447750853538995734082068639494207525808416603964002812866569548844806720858281560723110905139470 (-4857008831323665063282999/1286500000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 586 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1624439771387480798939634107890372121187302900783109178775837835418087292843159084781079475789844117878405188870350462906559107585597199085050553059959550896419707727162129143067378376582631475347840304468566987890489993708653642551158200971796752 (-486475851259409636206017/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2367388897621699303303010753954738616829519269080591832996222635606290687652168186879828756924107794378807784316032347025083019693910540200382717100545102235686590995702177096711748060445912581666742668394474652223862089476670768417255819682259075 (-2396517692488268218180851/643250000000000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 586 41 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1474966277946692851586919058052362238158981226742892981174688225456992204087201244386980592318660452814226241904315310380226951848284554006812194767508489789506728106833242075476141217176403320438089450678263360626013641185559696850420944403398931 (-1206283240925472925332507/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1183234707807844864181504172680348663863260876945033125034176728180042361885687197172646509414505966680903846886004508310158193385330998499593849429077821840357587568316523529208844882937513994055550561447891118045726827814961364215663596601741587 (-4859988271972970690076519/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2375187296782540653018850064610430114055516900494048350789920529039263048178429227468576423463384627027219393841184402967576019855940754748528312034465419263964938973262281533038384473103154086766040902570240283574825275183657192674856225700806787 (-974729929346042700016749/257300000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 586 41 4 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 586 41 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2084894949837008300151142917894849887434348784114613726007666315813326129980981287289867257415877225655276263395052734537172617139910640546435890038460013380662054291321696346667334505244165291638011912313074977562748959573158422285321316109762691 (-4841349324223754963910627/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 890959199601020779761012678952063448217958681248944806661130599199660239867313089290261583008186742924759553767485861972231509894694300822076398814947877818054482389160403297339068163609152640799866575535570822684092917898787999647582720142233875 (-4858387451216687739725841/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2363712868149329598110568481372307884498511263142559173803620886300338115927827887748911816414691565818984307683964126139269112067198803076967429564934734775328689788631551006964797796478632806429892949201999416382539373619750952619295831812436097 (-4837560619443604821328251/1286500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 586 41 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 586 41 4 :=
  .split 2 false packedTree13 packedTree18

private theorem packedTree19OK : packedTree19.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 586 41 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 631698124822502778898467821025728764017563385194921905187380063166012323219219160984375787799614134059931098581680819662656341473227356223503801361649944582173476509248683684769215233136384161314873411807235917909094339056136892410964786913263883 (-973798471373647169351697/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 308936116018444418558496051048823679213727733844424055913270480888391194448186542964666748215478145227478092936671856839022046538660797294746300254765571456171142929546991932371055900308868235228085081933088462553827916863989742728408576849576203 (-608439691947036505128621/160812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2942899076247754517253548591780286921099907510333953420560513145470600692826953690179380279912054607563555808405184747793313498552455558020177999284472308515897839051099693215954049578263938511708178650106953485692327988866097958926417902079725836 (-4877688468669320241662397/1286500000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 586 41 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 202341732186123183809916810192729781608637082213438895634959071991531781910318638054422961798390512661014373450114854891973208585473220647715381212403060053450468070041586154764731227580201302163780797864870760600192836113561497389180064640311426 (-969336774388397737423359/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1608005720503570005852567368404099434278580607006539334921182764870333213293770322722413849190609190855763048851438841830992548320030488698534725713095961113564789326932377351734191485328695106715834988776752601269595129933329732771524203031449873 (-2417639018760393000239769/643250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 62649851261330524378788286005990807238446168942799558701274161371986475466787956105536781601341991605141532862236196945118989610281759191578672779966902621540311161631587701887369118410909689126897412974941049781971117485163253527886379337347203 (-4848773612837944421650533/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1390955443168211986624672093454632729485423801492004145314509987110502124346667388052971137469430945506771114449342998731822601289763379591764384164412974831820245405764278795924409105391350885867432163095710736197918208170492415716826514053730580 (-973364289798781863486909/257300000000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 586 41 4 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 549163734302277264721269178350667014937543693719433513228643712513424845366026435616504922386212367146749434830617493433463173856100546470313410476969145120879200769641776832847666106696748663984520642991181984638326234821253414822780196260106500 (-2437614811736769671497791/643250000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 586 41 4 :=
  .split 2 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 586 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2921308696687374002010772438366922507311431531759175820244095691584820844105095266218950549877414691213603752025919173212130406964652725888698041665904256389807362503772717126786071977608834610607619349234965996638145345351737692538735154692403467 (-2438854076360835222908337/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 6854326810766037665581054652031148392206822851204316465752425677584235420952516902262555004055952347564240935384846154057733664541275742075681558374728568147041391724513508432963850508 (-486782794535179512084777/128650000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 586 41 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1179887234327881895880540607244107436718081376378650790761968302294705721632084449157514208298314954739318927708367407713524710804348733999275515584207798206736170834078948129420187879707855770502990280843230716127550685368640087108947013401796736 (-4872595920121547930461113/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 976495205420696875054162761817192662811283282023712083826505237257250531412216551913392686424075705702834778598006090978496869333177912710306528376140749749027592982056948886032126082 (-2411040788921224493199723/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1199251773367318147776525349380420562385449966464920446298878718535299715678784459824196975295193159091276768373056122513153388715101586800769162996324265171850038029577322566559501892011184085463377002759372576494689827114171552704426791290052891 (-4869192484389453692976291/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 894929637538761369486763708397721068378992887404618910518962882568468783199928971794624930284030206009519673987389395597166153110055907289059746719536285562271099695632158853700611219234187966148804370643303600916590015411509709802147295616979204 (-2431881281005284616453953/643250000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 586 41 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 586 41 4 :=
  .split 1 false packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 586 41 4 :=
  .split 1 false packedTree19 packedTree28

private theorem packedTree29OK : packedTree29.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 586 41 4 :=
  .split 0 false packedTree12 packedTree29

private theorem packedTree30OK : packedTree30.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 826778831370473910362400650356963368347198712783086147535386602539263299508487210063721799269831979920441758830448003264023730469200096326691188439155433452848987520750619384555826483743842725898595441347771916751554220414739669051239276538441858 (-971504574170683398777669/257300000000000000000000:ℚ) true)

private theorem packedTree31OK : packedTree31.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 586 41 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3252687942034017280180716693830206258589388411419907093637277418675188105221769760268049903729317320906030569512769850966550953057761269478403769850376116245296456490346346022754476917569151015712909739273550031243250438141883581424977524115018013 (-2409832753208755130261133/643250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1731280923847681421548788532225137388872043267679506858455387691415644146534349890220494133304813954704194865708235485386771833706415073650944783830513137208555794194673984907084708925690262385992568585430460594136983335520938887206929886081646879 (-4859889616173073727076909/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3169261027363178608620570822766388660551052661395673494079744710957349629428243893667589929811532360434529618453203319323544318189738966598542433925357082028452917203122780329711694353565428406059174387185974086660035064849895377266082339164545312 (-4836941351047089558629811/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3285990871274270872635061941577888754281832569462723312025805844836996137358833832785299390537393908868893355801477940933164724512753120255254300339000977456400962815033188107792347756833746806092889614178360546362351986403767840752450710795456802 (-4869012125976761336429169/1286500000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 2271747665184913081198753050876246330848237665556795711853535663384362750587224745169394477972423105632313441931006486471851710720957945241614749787622200942664089290957155615622883094511662649909683349634819194369186164356741533155191591031165206 (-486492344227696665908409/128650000000000000000000:ℚ) true)

private theorem packedTree33OK : packedTree33.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 586 41 4 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 586 41 4 :=
  .split 0 false packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 388544211939096893143250829677533985046625226675074232411219140269166925232928199475548420849797993565522186938940618183998613677663874359100067123940017829615086401969460492130374020492871850787772302312635181779430887070515166705176073349308546 (-4856969091442119370487913/1286500000000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 586 41 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2247487136548134441350764034507336922191926281889649098171231885580973726881981367021324693848330456719842352484636841140592998269464201233007643426378743990004582522881351831944764516550413501598163367280474217184398266824880153503712401564934429 (-486969744210088532041383/128650000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 596580063075280247118362756709749003192446278955905323358332219696559318754734162378123296948804452680798607428730711445801876837892698866561700470415921714639678910881191734654161709187712394968041741423111872046124146215578119893883808734064927 (-609203905128711605748717/160812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1968309848723585410819338022727184585541811476864916942428194803370828530456630129350968803312286622755657422420173628409659155436719865614619394782369465076860186616044313239808090550977834421141332538574795850525935388819982530040903899675210016 (-975263860427532491378907/257300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 998058893902083637725727941572185096491556785274387240779685530482067841966778780333111911757598228809814720659031282301158582235884395350642801632240948600915399020631613107989113286052209583353002478621062835926409393552354156537792939583041826 (-97455157686925117129251/25730000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 586 41 4 :=
  .split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1059008843562282975727666062079680815764913555929713104331127043609088493895645689650319935370736003783819867506014661242381471249412818151879936164987536482829846752386828237573317495171010179229689300320204319089713447691879048659242690569093407 (-2429126947732884699025101/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1958750364438385434276952403840654559225974450860776060934840466659280190047554734445419521747318164552715231310872461058283079783410178935754012757200264806787417270969160387260439809406256370681457153837355114531375792097582326479827423122493728 (-4865679563268159365044389/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1450001883083274965858862566006154976253621968389686126435781918850651148692111101132146703776558762734584376231028077358910195443775735468560652864651025128404136476450052601390144095923380028857356555617551333237798121462465747456669378888487197 (-4780749203075379065961111/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1724678417447218520740072553371378612302924427626971926407222192990782996346119868086129434078572140802502205518277927491739615794379039576384226119319762620503744698528034975428411469165009867365718252426107853209644382409280091328014384700342562 (-1217858361811027037068791/321625000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 586 41 4 :=
  .split 2 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 586 41 4 :=
  .split 0 false packedTree36 packedTree39

private theorem packedTree40OK : packedTree40.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 586 41 4 :=
  .split 2 false packedTree35 packedTree40

private theorem packedTree41OK : packedTree41.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 2571642916650253587552783700297569769276208415133100948451740005449326089780693223925777541868110303019132594745494273606924124729337101552502987788902107226779866878956853774386388745091840789259524639577885213161883456341237505387254017219485826 (-1210776031347572046205599/321625000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 586 41 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 737333460641469961664148620909928160143483313923452128723277764777085478653130965855107092036929894963100057990758412091749734790279125371662397774607122841279616743453928029529083227294014078401085984604801306340908053206828796593329718919893279 (-2432451847548702982925733/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2291872826714462526632641475495883151740699867686667767756192165432294330434012757809886997782174605465329537433664005010338345465557255838909512441292908044363979988754223989779318317638967795083485513448567651482108920635895213706448187917041952 (-2437156779377805548386239/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 738083820640620320490973446323784208075345747881051214064318095724115608470250514552434755275173511413266627682079130535422919728697550466186901641172849243049748465096711023919219321348133697103688891454432844402363906589641694795827629091975453 (-242528285463621543535653/64325000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 586 41 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1531735148135093700167169824369327433923316557728877203020176157764877384780580227225907135867040592133667277591759315931781574319504724593063519621889729567597196248020332020696698361778497341807900749295001244202932218016354330971477945848910111 (-1211398683017162893457121/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 321048173531800290356526916040018705287407405835435203747512077734352360648337418727525017828095575344892146482959715468744578658496153204706006105136752837082974727563081045458672836656376179161221981391171697000066842369770830292242695867293984 (-4860741863945234295194769/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 608774038187820902661624304899730157598620088355993469721882787524289996618921008854360433951408808383314423344416726332366605992310187371594487334167875243704071536022606075740393744756905998382307728395498621465590244243625521004946983357403421 (-1205202040993595916309993/321625000000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 586 41 4 :=
  .split 1 false packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 586 41 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 628285690295682645585387040302231664036037242002006077002451158923446695754460114646610035121661044456087354288197911228324520626971957558313465222424380138463380959042252315025171187255429078229441413765196097705675065597061891503634728254984482 (-4872798731754366319403937/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 956837228678020554341227653975979880868544932236391700966813150490479386684971119480596435436841020085582184607762898297025605831802722806406635178050825440914326645017193907248053624300994859362544526757729006319936939945180436850753632343470370 (-4876878945234864254407113/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1355276252378303229056368607788432314108697077351431591389989450606702400555546641727405736041433365695376062306418473401563697124399968881577121979687396902646270005215347758749216882187376863759475074198685215196783811283839415497786285602263330 (-1202174919498995730055569/321625000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 586 41 4 :=
  .split 0 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 586 41 4 :=
  .split 0 false packedTree42 packedTree47

private theorem packedTree48OK : packedTree48.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 949105535708439453123649193374418042355273597004288234900183519809390630018956140630234374696488612231356746674416605583486681895085281900898503621893258381300100541434752430321198244589133293222716334131929175445008323144185043860727789103345794 (-2395406238937126020849063/643250000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 586 41 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 595848300585134475460878227401122129806677272664145509793207484898968504269964986107764603210338141643319274990247287074705084868579433329694111863705229039597434477571192384089125572311083648136038588125923935411890702283845553568471844557992223 (-4835817499410535468452657/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1118868963566676807498627242587497314518437249302116195641648834497971430059225871361623946571916850535243468530195163448434868400199068614856003365071315405214433720614843725495431596505810077426080452492804274066551765411889974174532015604805761 (-487582248985291032932283/128650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1095998924314605287872603390416681958274725785312372409017774654260561529631247002520451058352676242552891900095654583389967434421755914440361795842586164622597960423498630474057718400611699075308941704780141850245309540133740273280946109378834717 (-2431375670325903335837007/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 699924388950994045598217463142724516138605701366276071558935604918895785639543250580526932471500667370569606158649999437992175605568363602198667646630419005309958028314729141911611168174155798721264987476883718099677985357363828189940994680377634 (-4869561363260821524876381/1286500000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 89201936826921464882578462742563890139713135040176225929711875404213154755910804345493552444385316722910152620569100841174206771126160063852058826227289206361470565447776724830689332790481188678718960600686780611934821987201186248640008751567126 (-4869981849498497449051821/1286500000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 586 41 4 :=
  .split 2 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 586 41 4 :=
  .split 0 false packedTree49 packedTree52

private theorem packedTree53OK : packedTree53.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 586 41 4 :=
  .split 2 false packedTree48 packedTree53

private theorem packedTree54OK : packedTree54.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 586 41 4 :=
  .split 1 false packedTree41 packedTree54

private theorem packedTree55OK : packedTree55.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 586 41 4 :=
  .split 0 true packedTree30 packedTree55

private theorem packedTree56OK : packedTree56.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 923402449871129357318062411311414794106983885287368026552854380879005862045653680380948061677938291771620348482634438290294458555911925414238441113053401791241201998237837178290910068789015267398557051571934049044371918909369344078704512337056025 (-4856039685291745912485453/1286500000000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 586 41 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2844908879445397719524849129330168681417220954129635428276218925327009382393304457384215578938272971674734966423745457304393262150169800723624267964495891838219648053983425205858156888952694857131487913363876819256351930146937909159444309844664449 (-4796114180476470977047779/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1885932911903542623718693709468963861547260982597742230619310704854788404490030438695242544567620934900731510891366238774677417470318663691545019317029477672725911179454076639291800563980642859111576549592007237452964659777907848102848510548308227 (-58585946023536850621869/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3210618527334380425520046054517949035280796090161165191377936744877256497469892407856149619073013062143104446429429974749163368801381606660459339063000662106780526910950528308535936846802301812000594457267030948322418832636833201806045953613402241 (-604092076768300601230797/160812500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3287264800641059059812041726703085439620952071576572652476328949793218945827643042402975813972992711085836094813591259359634635188410328690876215986583957521303691817640119893817358527230604806830825715520307540124960223386462250401310320816042113 (-974179937256887074079121/257300000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 2325335449690997204777512781719190548880412096229824535003667026584000690254913934855327557599662223146020545643427074961376577448334859533621431006938505546812626719457135256184742298948003176435450613531061890449353234364445979198512223145115778 (-2432438578798340203978029/643250000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 586 41 4 :=
  .split 2 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 2837849770337870812944841091652142041131045041484712037761609209885516168652025229193423344974548036963043920762272718707556627740549630698162968487061004979567901279549226868156347158000341483633569751288403961879853720173643614558641972474187906 (-4858954135147928872228191/1286500000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 586 41 4 :=
  .split 0 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 586 41 4 :=
  .split 1 false packedTree57 packedTree62

private theorem packedTree63OK : packedTree63.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 376607085616878983326122529052377510387240547751560065471582842792894550853946649210683373308642591964501472556050139300725969926675817814293434453953360664165382280205448137030442080503445131612512860314638181588211114974432685982827241879773465 (-2428118527728188558012439/643250000000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 586 41 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2310228776477062487428310664626617995008775012931230344596433925062146170643181903261262574849121027146376666364770275241462789405123707816121980846663400010965120623004832571168591821001402101189984431001740110659812185507588653415644004483633281 (-2436175297595215326541641/643250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 479280833244254925657336072258340524326011359773817506967489245057453608103517184487750689600560569172437462294048816558772399227267634327169353727486103507184058103691121082138925737045793974081618898152342421828917658168448723386288408603349250 (-4873617202340820081920421/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1730163823054723092873305529222819201946536428408602656569073703109511452927989871105956271705241456944661618996673166841989022957510805670989448768005115752089370516815793502878353714744745529774277505680905523664364060366518682081401450921562371 (-4872401144013376781910051/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 820174241215500362293849445441287051743507251939315136749876748572389319605646677353243435601002778550295584948571545193200983142829710662191492975376282658834154486369994913185624251127108783485977443543824802216940435015497778954441000640741633 (-4876106055135749161472853/1286500000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 950687730508090817658881183742374433890213686486637188185751826469636118815924783092423678335201569515459673979779885841076954156231859600085281242083070829020487694837328441109123868626697901994709129788962898539921319494670005704060731159957634 (-1198825613550747483321267/321625000000000000000000:ℚ) true)

private theorem packedTree66OK : packedTree66.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 586 41 4 :=
  .split 0 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 586 41 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1229824515354346890799313067653583274895906028749157593358684022664429944703725213761666561498493987030468110735485931287656294087740271466644019295486066919836992710108292550326446712185540031034851868362272664545443734602711723728429595762761985 (-121414568796440435828481/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2198368354293305820630173726891364486928515933165450483934435566450325234955825569868067145310341099249586693529058640033095776240386579510318565567469437799669537694189935001803653966380704071248698089381767995053612034653873975513087156347576450 (-157074217291345745258619/41500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1437891023728762397184761816187398174460172011105177551859654870953942150217783944393382728929750816897139402511533863598115233758247062475922798699455733055183085088066033318671054794249798090544856203991546215514715437852151320063149517303271552 (-957408800861236369092513/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1835298849415773253860335435617143490039731407270571805422013550157121732956574596191200899661983400344509382544069879046878215054344043973584070373195999944631193599479171500976706282264340397409252463112506126999966029872706665647166498977841282 (-4866310197456814309748841/1286500000000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 457796803304693158803672236490970044389948837277513402415439692159277379089556812941262351563148441391384764733884867851032134734940827898693574177978928655779434192848611753194195463047701567516395522977320795706551695567965371123435471948550274 (-4664055803367848279590521/1286500000000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 586 41 4 :=
  .split 0 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 586 41 4 :=
  .split 2 true packedTree67 packedTree70

private theorem packedTree71OK : packedTree71.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 586 41 4 :=
  .split 1 false packedTree64 packedTree71

private theorem packedTree72OK : packedTree72.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 586 41 4 :=
  .split 2 false packedTree63 packedTree72

private theorem packedTree73OK : packedTree73.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 1734458649475851157904940920052815245458484915912614419007526953515113043316980346504089447174494718494317727474911056994345283380451543301221917090176094620522079384024974055546822308308698500264310012212114036987046845685532693656603184603222286 (-1216156857581675069881347/321625000000000000000000:ℚ) true)

private theorem packedTree74OK : packedTree74.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 586 41 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 983946718575109128691260769821857974219982552703807629272645491815202271990067621201623116026528982793914980655430636379988525275527855347960309452187718986982673320424444123917550055435201992385372079166161494383930235022446911842370732120805643 (-4878135837987955330998261/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2129702053306107586494990767926076279131286653357360727126728279010585458856325715389417139591355487583018689556518059921730510382795818723257624991774090612063868243502833663046239453084949451584926934679496935871995065894762230680020243565138200 (-487726925174652910390761/128650000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1469645358710842590336972765218148701731726368536377106974687568336028234401345173505341810922310350608549954345825788050336223756538604860336081373783868510407500159886658582981230631820040625838689511570083021819262657058179020951614492627587340 (-301841753846207522371851/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 312803981140417309646649973610062761827935789895691489595116789039571522829947631417632186428257381801257289086146014622775576718676301506066189561767997293088086967323859846736212477004433894491524187944964605287190194567763603448603762799759489 (-4871368687258714284897519/1286500000000000000000000:ℚ) true)))

private theorem packedTree75OK : packedTree75.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 586 41 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 570536543844853953125529246274153543738935927053028112718119552028476755585498107281515044212470374708498692043659151478191946233186861881979922909504156398759979528911009681824733438932625383207206331681752254710221364231797920479626540719968549 (-4872723175823857142857317/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 938914283102655405664267940286042821939983553473501999841302923144987018919363844639366366834991038380744796816111563852209396407483788180264877560219571357841353942336525118312807291399948715494254895170645624728851378260786876202828108460208411 (-4876681052081919746197479/1286500000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 586 41 4 :=
  .split 1 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 586 41 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 969030760992727753172323791712170711881381023594718402711693411378640241290918176816777789390272990036249879647755620271350351988880845782434186697805599450198768163122315208114332047449154373469267755989787798666958445436759536488840262988193920 (-2421856552785478137458781/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1100805208280280051391027178401550423488644281136844881372293225330898679506203925309176129510358031816835174421953722324192076362249894135958839407347843058585471989452362977313180487073472243444956041740499380591998372286617580471720107060904203 (-608914349609762347321581/160812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 915905465800199334189357904088646379939740676705823603382311439242597952897179183154358616794546627339874947723522640880341900317483224691789626728857939839022667572102586380214502285404001414948945058018108941056052895964143020170559652600676481 (-4848759466236286767373293/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 426796188375910223933438374502265143146724256389919582178549771507816907296588366364261460722079886628787893146075906454768298883911264411367039733243082804504429622830077190413091078950537480863853040819122547989700387217125710242095500940763396 (-4870813415563908888243063/1286500000000000000000000:ℚ) true))

private theorem packedTree78OK : packedTree78.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 586 41 4 :=
  .split 2 false packedTree77 packedTree78

private theorem packedTree79OK : packedTree79.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 586 41 4 :=
  .split 1 false packedTree74 packedTree79

private theorem packedTree80OK : packedTree80.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 586 41 4 :=
  .leaf (decodeClippedLeaf 16 41432437711358357844426327995000886319149664935997949318956023024553875772762267907892110623002792624491067996486667398942687362862959763126016089801702105831513783229296918314358303363855753146272119535996959241730677613660445928915989765980288 (-1217393150023468382749917/321625000000000000000000:ℚ) true)

private theorem packedTree81OK : packedTree81.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 586 41 4 :=
  .split 2 true packedTree80 packedTree81

private theorem packedTree82OK : packedTree82.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 586 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 757830806773486197524699855537165691557075357751150718294886619612364327511170091365472241623933294375777530884073181212837031055827055862813871098293055536333399902638313265652743638306156995189934183519094657211634195610985966500784793825726742 (-15707900454622180216581/4150000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 12 5409167856252381350297542499574058958237009157228739089441747659180287551993923625028435563987955211806358650721209388522272623519283823310504881916154368920392224550849084268107530370 (-304454281367411360776947/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 219924895541657202261739623356567107270877341596559805622353002377781035805829764879272810060099958307772143855435526474896315071161822821633934160619412274006186971727949550287142577045110358722634453756318110244537063863756545714780848871448706 (-4861668718074399250060017/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 346430960253949518832238792847660375349391289476012851291828114668015230175430243874470957162023037397743444632803755219198331803020004037630569589804368216312285417985096811747305434068849193655277622842185129845357674918674303725687239506206849 (-4860808332571697101669803/1286500000000000000000000:ℚ) true)))

private theorem packedTree83OK : packedTree83.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 586 41 4 :=
  .split 0 true packedTree82 packedTree83

private theorem packedTree84OK : packedTree84.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree83OK⟩

private def packedTree85 : ClippedChartTree 586 41 4 :=
  .split 0 false packedTree73 packedTree84

private theorem packedTree85OK : packedTree85.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 586 41 4 :=
  .split 1 true packedTree56 packedTree85

private theorem packedTree86OK : packedTree86.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree85OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree86 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree86OK

private theorem numeric310Collision33S2Grouped4Support16Fast (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (249/80:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision33S2Grouped4Support16Fast (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3084356037/1286500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12494430466437/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)=(12494430466437/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14232853180157/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)+(((43460567843/250000000000:ℚ):ℚ):ℝ)=(14232853180157/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (249/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12494430466437/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(249/80:ℚ)) ⟨12494430466437, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232853180157/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(249/80:ℚ)) ⟨14232853180157, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision33S2Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,1,2],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,true]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision33S2Grouped4Support16Fast

#print axioms solution
