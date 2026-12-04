-- Prove2me | solution 1 for Hlawka310.collision_cases_Split205S4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T17:02:06.285672+00:00
-- url     : https://prove2.me/submissions/02d961bb-2b75-480d-8b3a-4e1a39d7e1ac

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

private def gridExponents310SharedP251D80N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230185370998, 10230185371001), (10462033523797, 10462033523800), (10695531002572, 10695531002575),
  (10930664660319, 10930664660322), (11167421647322, 11167421647325), (11405789400193, 11405789400196), (11645755631488, 11645755631491),
  (11887308319827, 11887308319830), (12130435700504, 12130435700507), (12375126256557, 12375126256560), (12621368710262, 12621368710265),
  (12869152015026, 12869152015029), (13118465347665, 13118465347668), (13369298101033, 13369298101036), (13621639876986, 13621639876989),
  (13875480479663, 13875480479666), (14130809909064, 14130809909067), (14387618354906, 14387618354909), (14645896190752, 14645896190755),
  (14905633968381, 14905633968384), (15166822412403, 15166822412406), (15429452415095, 15429452415098), (15693515031449, 15693515031452),
  (15959001474425, 15959001474428), (16225903110392, 16225903110395), (16494211454751, 16494211454754), (16763918167731, 16763918167734),
  (17035015050348, 17035015050351), (17307494040521, 17307494040524), (17581347209332, 17581347209335), (17856566757433, 17856566757436),
  (18133145011583, 18133145011586), (18411074421310, 18411074421313), (18690347555702, 18690347555705), (18970957100309, 18970957100312),
  (19252895854154, 19252895854157), (19536156726859, 19536156726862), (19820732735859, 19820732735862), (20106617003723, 20106617003726),
  (20393802755563, 20393802755566), (20682283316530, 20682283316533), (20972052109397, 20972052109400), (21263102652221, 21263102652224),
  (21555428556084, 21555428556087), (21849023522907, 21849023522910), (22143881343333, 22143881343336), (22439995894684, 22439995894687),
  (22737361138974, 22737361138977), (23035971120996, 23035971120999), (23335819966460, 23335819966463), (23636901880191, 23636901880194),
  (23939211144384, 23939211144387), (24242742116914, 24242742116917), (24547489229692, 24547489229695), (24853446987074, 24853446987077),
  (25160609964316, 25160609964319), (25468972806074, 25468972806077), (25778530224952, 25778530224955), (26089277000086, 26089277000089),
  (26401207975772, 26401207975775), (26714318060134, 26714318060137), (27028602223826, 27028602223829), (27344055498778, 27344055498781),
  (27660672976967, 27660672976970)
]

private def supportGrid310SharedP251D80N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP251D80N64[i.val]!⟩

private theorem supportGridValid310SharedP251D80N64 : supportGrid310SharedP251D80N64.Valid (251/171:ℚ) (251/171:ℚ) := by
  decide +kernel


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

private def supportWords : Array ℕ := #[651538769803722280087710221941254366415254316480915177392548606528865670976885663388775084952425347661966427715269834996987278918741388777610597275908534263954851801718814123856046548351295340868223395040134768381903789482254109466331537610369799482020246704244007290367729952010675320749734143946391528937300075041507034113598538726486591468162238924689627142923199500672494900029856573356167203871854750789519474,
  751587724648005950808729570849711264769715067818633572396097029168596932063246300173890257690850085037991670590428343292006382588131046083104953377790992347466214623692171551164353841007085182237792751135683069615825588805766239846657408285621448214424456133427788613486206154585098760864558277466051950220798472879111413658490333767737809889987527434345434039828327220635294125705593654075303733457651069327151059,
  921044487257157350393925938468903228698157013220268379677535073234458635955546433611919345345003280395628239920739900659734984917564955151843942220956106837740343759433773874682807364914764563558676569960029253571643643978108539640826251406498125837908407952458550858661159822003887923116120679861745880034011410956416438696135512635332905557793414677973576264795421841873892028024900325100027097787764271007175673,
  743603437339007961327845840772074359342894441165727321665474249408579185726327641074859008216975994528834709674013598617554794717206597345180533603864206602923746226253400645910364388291347433241684034839237332642502498320174221439939932688848526086493503930794995438519948632229712353115407389808737673503531558146610107891479295696018703706605319456348884154497758399458473177181561916005158998026252814508387422,
  613992583219207563304076583129350091408544168351394167893770356895292443709826585200373392687969664493271237069168767069696006466974860986048888376513058572550361356980686722944087873327466405525649551507435496154660125550203661512698173523955737644002864567599498654165305235383941504804780396074612879565942784731088436105077303149278383727904314224706652012592572101094230658319767104359229198478628570074095110,
  408000272008724256616318785700915715884363721624735090227033089352800157756547260672408172294490505716112715509234706565675082150073568616137252632942015556500315196854869053394712388424839345881623107957087296393650382112189878711471221153330955275198636068892015212171977974070184337921410814055874076409401395026998875723877906277475785660940855189346648557452916157806993587980999720197941856197099938311656566,
  333443307211764004383411227327218969522088278671874113531994047734980579890401781338824075103558453429861373293487455863472658830602264676362397125543490659967501512244308449209833978233778694174820170409439235961826643264482777783837819518186616211235234616588722946635407032789324995278317291767549458217712929966417703115044208977265746048003388775722785523871725287860229313202366638183917631863521728520830878,
  641596294158748007321562725730845364266639236186126478740916044216579395309289516039260980951214952692389451255533377109331541486062266391349577893652031819998356766939650870860562064160284002146537299678687054415233935202477302999412655880888555342560128286131679626373139224125344072293895262401704648507994234664552736077244000734252778460188873125356690810347816021131441506851237531735528187296004242006291897,
  747104847064500176063070393831975271209254313964817844749853854826291411035275556934138251331813073592088278055545244243772121735069693442577669853465938033691609628569943665290443449347502833146160039157559539335989100192422164613849155582018319374497511304979247621639386727904385692183028199364282434100637587946443194584974703356093751735513736953853206222224982677558192719932811622898587492165643434583465601,
  787913650573190750539575668309962672499535097288935272420384843746855811675164484809753511987731980310411886260504920853225779294866401024113569396387745447438053629783771393826390180283595875292662835689903086108962660302961529924317375295941984651186348821646246743557788697188393587761758356675415445588776969381584989184065534755706661311246089667896988677167419016971520839804996642230373202328269926050912280,
  660971442232257603192108212659855604550402532031410180010043295829526487955459758287749328785808139556851463160144073652847816083894691077100296818833064840443292713899477288104387889568767467103772714305782000396248029002432451279117650963935575147248747598139168279687661615348558762324982831464726213910506929983258237327787586665445929558265134492612447401631956899547409537453025082176381070655573110715281247,
  361884008235424654684586806552641636343563106729219843635536078140385792520942789747746579215777658694869010280015220360360889976640909998599319269968211325034029406328196349521930420628526285668153974504456401636523454781399523835797616945065686633129662111902287915599779938620222014896872505263338570159117179065620792249653351709310522375692252781401072085718111314791160457788234906038476969617259772283236972,
  643249948282374347084838979534578784318619504671685206905124476422990050892486077723234852437290744762638494194197775264532442687296010226161542239008936862929116327445614214500009204536259725296404387559257779451487684412354384013468129214335999218853256093128398677457804805462586562234421068399564212118707259064654435125956013717026085926667232887459649263608791877515210189575783468166940456431842862064612654,
  420385198534375514505398750173669883904111943612002554627776632382657867662873385216401044301991743837076043040816144291697731511988792925727069749509390368511352443693726897895880755483904838708087535161524061251716815422638794596874839100431951665561930305931029626954390942855884970364854285981132863617028230242207750529732167586480895855637479644211906426395497989458634634504851001828183061645406905360564193,
  620948153924067584091202421054974017153092233647707496979678368154766920400774661773561550714134621657811883527819713180154070095931786605061686664015466804863026577647184218189900208185769640031819785358748885757600440409262641902135602115212711548813044835786597146276645238380887052292797528356090492025626293901322298500183396230246542077859619994991381229463277383812618637630922872734108422509577785127099698,
  689621989597750055513307849156831899474814560440429490674832203926938470782532048040553036968284261837901262758529992260754287814736529241462888602309069654982328767557177405802667571085165039315614784809175041500284248071673859620725874266602009480485094495080798410127946883980835707054708057003528284426927124366007223773000597940008800934865555220139244928950110479900692228664966555298717404378930649799448163,
  377560048424783833726099151575814284446971223875295464131626338428281838971186647169495141540455719259792817817048717807796271057115882726909843453681059191394364075952115338019191886687840158520948894754070791852011943503492372509199122220937690543913677579193690436785219021808402567038268442835827285536544931871425664079257068065679145018225020929409753143514153754715227925331593194836616276127976209296357922,
  672567775114465425455222273289501891689560021345738204022573098022688008097521496379607350284774995752514150404389697135097960709490045846978656206266995715325260088758843283120037991073153424286652954823818081111555468218296005920197232885010301910854990908172532435708174061274905263037913598700605156005169960593373980841205497973525396966196481519101441779985169091490521370554700123957891383573314177660331033,
  827703317483039552487029847611418576370905990195770050481189072693355780556929548196586167539130946740895718234046888227503691518891860048968725378519022517718705746372946627186880851540494957445030172397635209441707168208091485310256668542798553273833017063973650192915262700279639067886349644717177377604764451181663422912350995211956710216200916052618320181737067571801857914933726352728563382841668619611346179,
  284689989211197401678309945929914955085977829717355110153795672776590848873181791117667632318793596985381204652499766789615098569152802753171228898561843661946871678370897416340849341875625424487425245085672294101452884049662711832672056207129206317771382046842350062680124397056582295341389253914316000498741478747432521372219060291092556638032033661335006716142996780225628068232820334146927832009806316188788268,
  853385445606204536494981738744430384449475677564512781847015053711819697239170419872056901862407818183721098827638075637890968332540632316859346671028644859615898046869788027536938834247740891269587914166566710198836533385273570081313041390924307618277396762443633963309203155470130938936305234342769286809653314290466467521425384933323654238892123000679642972458258035448682342341777336258171079023660979059755913,
  887402970780957399865998435239091293920667051234028448816169987189377641135577770958691573174541104711821027173535794445544329977521437078365294485415474062926530747519713492177466390446858560907270206182127839642050120483974149641008882453731171830523409488243968117412645752809185356858629755079921593958983140648363732687439544551871382680833504765682349331974746948931321897561283872367421769565130036588453106,
  652216647909367191170871911543941779519791347997067245647225972579401667318206349160381542988440295560668469432617055948635713769474048722322215572849242868322727404825813048355961833655585805637499126955283828222089657071971011349951022803983718587040451661128041057072040647530572077449358510800729983368256912910975589500015396068994427513783998785938362358305599182375276089321243578267163330396964209240166860,
  1083728349844072533104065417907187351889785283077730123376053985130148241634924258287351868952090832308236629241067583871537996075460653945438546509420848385288361651707170243521910271092991037163266977807214178435645838049532360992297625889933571368263861738493547853609621888293550367687112098476622771609933328818999343702515383552366754907115550104708521599603994358513266401514577586489524917559226167558112447,
  257816420151076415494535368739337614168181932750539723763608411726562182340299289471935639364398499572096777653045077005085438273793283714788526499447320027276110129609553523528505880872461760653430475472669609160179819345797383199775604196029926537806207292589769221644444149051669593807694199013096084650198826422803729629610472846395135523631024531606844192589063852725507760382146219015479083365673996316445423,
  747910224663159525032371885659461407482345379503607489305298927061479767805187125593441753094564437130410850764349926258549343362173533241050647930523991897891193944901677703516455703609986152077746992267544609019098357273926000568087345319790304712566903916254550665944398635194606183958174554912137135129763968106496339664763511280225317272248901354672717943811010087656453735540610553152414366220548005171334404,
  798465004050394475173906906579248590424266615685730279467688806681374733435075857166493288341350542857416386419745661785892631342571138738017211479579940580654987535381399932023165663548051292447662763119664057736743413632408205169790017995158411596133960770219988561326781464887379523654133009036599313305109943930585602163804364161688055443758565266496423844910028404572774902987791782881978196773493534195942208,
  868606337508378033243212228904588308873248972207814295899211320331487320847958998171334702442460488697020522626167208306325915927535567254921011056354357844030773676298642927478275158134410147115715574648196676059092777251817912153628128649596038996968499398097062914427312328983420500881975150514891654475900852217763431507554340052122908059928345799327666497235637051072487559041759674179439021750253325646498261,
  752218143846189940836728429547352504727816516145860784367528602851675060590866522701679966107348061909820348871360782327028265129984972565095072815707290205809581806900720722283007496078148379915934991186009181835673175353296124677541326719691655724087496875697004544390656072475839129875985513889556717052395708115686771868056552496928631585350189036485486360518310173309247738526138574763918734756483979195654384,
  400986629485985253209178024255602880811809947720183485867486360036055720721293854293050703129248660442256077156263731610668882567219863197203037509217726250199974747204784828789267509795652086680068780654859976128395624942638359232923763978603112675543743528165667645343933749791596274217799885890005604285898500178852524717835508309400291243683003419232622945079594414624138144618207923877191811575714143093869392,
  766115589124952786764827778146885138871011031578476986530368165709279029944869816067452289515763368574754696043425481297543400892980924999943421046577622409110926055453449666089697727977323664019498352333589314073206292373027891049249810347022859921918755732310626375413087290821272851915151666114509152536813813951609904723302197166817215184202688739315615508411350731751729824163339539458955651973245345541046090,
  878588974911439759765180382180769939811342020362034653620511853028141689613406430719398812581719187788588188808941344935848252047555371167265393120612174885455917818305146035950232056857591180629891188415962932601469080008962912200071308144892574477167401050326797981226577935100334515088862399620469962884790991870288611013557222659835228499051291287330054273806304788741423029902023581656708313674256564481405645,
  503648336264944714873969191261130275117695829719760060894078636998265359710430395617231316113405469330521481707171000191281273091631407048882915214167490674424209788045558349417968136346491559227531023996778420407861326530756027765527122755767245419096923554437004693227396059718213130162457596741036355148270358111226545363150925835890072395702854906118763229118027340004180588420190413233783946554271897041939589,
  354036037705834903393587351980456446312229353915978181975894210049953912490374912851014345678123111406035745722093418232632832659233079525852751524602137445984920468466732479740230461968616355451846746016607903018478387791551120706323606286832089603707476342965338325373408164563502760265244307740571708204199349056493072797134753787979335837799461024753898292094541768422976476183913118570072398265419366185536412,
  20332290801860347423902406294477276215120860171048963532509201314943592172572731762872999679792385369272648041174870047613447609527462429627794930786985506991221893998344753915025771785623504857335533246207410289960507850190886430329413380989032619654653552136039854301188397279091994359080287119322690995479240]

private def model : ClippedChartReplay 64 556 37 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP251D80N64 (by decide) (251/171:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(557957149243/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(154454106343/1250000000000:ℚ),(-22555900717/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(154454106343/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(45851391617/100000000000:ℚ),(135104415693/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 556 37 4 :=
  .split 1 false
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1380637888992173306423848003464203410513293406879767658293281338039084037077309369210696837189937520885183442838277611402211229658680402977255552160919360759843334240561061943768303456228625076766091301393077325095623521479514798150108571960365312 (-58938165315625567027509/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1078583607384874603602362224168345441640756470372634969828155545729984569786227202096288641072337518255255615827728729078585167547114550374575190008443663065095050725373802001904363892485441851709208835737073594578459939883576187886141905275121922 (-2933077618833478311981/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 785729987536106166427524974103139814835726363962000328063295785660712395718505962539261662621710204833422676520954629667876359814544387364087273423658216281688496358326496222296067525710340461026886344789465901935459393859829521061425146453078275 (-29576913103893395283669/7750000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 295427682513890825042968629905740599362070106657900151950757279184705545453093696694902133638302810833668481778097320585602399972793089840790959917385198974827369882808543466076933492149036656504046817855140359340638901911345025522435939189608704 (-2946458914705308194373/775000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 561981325045880556510460155551315850626229938821347237951373363937092793033167881753937103199923395538406344615858678647591768259558105728556864012222481050509832232145766380508126838806827364996458509749619831783376993482428947830851779975045379 (-58531696119656923612833/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 351661418497122010540743697692276563672636746205365399773843695001642287642888910101783164275545144476422303181633986708699952468848165388813297746965872277018690228892691649126033820172291059416895222655865904430624647374506235968672526109835523 (-2958355100383026993333/775000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 590300408389253193137208835786776426600123742506621720620142105441785397806829689169477080612778429548692063843306430351673311234249724704174261800450786438303764205383985005426384549482599734755576734000735280724231374952754326238656122355880193 (-736719548725469464407/193750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 26261975562477858809761643195045712850580492791608485103530800264719097797089001339471373982834246364964617700825689538301162257466322005792106134890143495442476712079511607396783712659945667614565708582953598708252804540438833040753014181175553 (-3697259983877762724357/968750000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 794495926009930924214729646943620067005013897355841577791166896077983533138735997168533286161312004958025971857391099201121141101676882216335597974901645868984153839477732415495574308600436176977516939817293285672008308370454374404317940090327170 (-29419546810629238027203/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 615289131086578181033241888731839243200350638912378476279027042162509563821692314031503214205520746790844037689992249870838557601669158732718074082948750358986024382234976785478784987717852043644346402285750357349738462644925059934148500132090120 (-59159307695590361030457/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 646551595816507525855077405118039902098870459742471504639507944095545069262145441649841329000645071084141277786686819512938687937418796323148107905363599652614507725593575632488632954627171050361558402253483517183750399537983705453667567943360777 (-3691700270340409642089/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 980064058796114058793182960458075655436211650970890587857739988250521687968226079520245659538106487426168493355468564772253700505958658123182236961363364425496034279154888579965775433563249618316445725189050042320701581942384110010696939734360194 (-59047149092919869521803/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 663956572114481411963735523172443655933536279684310665435149563143397425152151156081814954983003681117295887572452232550745664124980259723702449389685111102342046722765925186873061447233632414240130881640151915042432528377840171283980720767074570 (-7365543435206639931651/1937500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1188025858506388694343661224860266970527966904293875702514786515216387064460148378167660701424720896228489551967475237794237703682906474181810265990314816801337906238909480610968323077054821124812135633620360205801016037728861541342725435915030792 (-3645369473461623551427/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 673542467988099137082774881823905121430865106743878133877787914561908043399265933996335988826400573893965706544389038283670729731530925597012734278194579076702921536254750959261273178302696170395854996245271743228955597682489502391324290748145928 (-59156236308526028990883/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1058311150458379981586046339684305075169080123935017523954472341533052978660651611355062874326587676929761502811979102240657397454725582700889762236570406639946605938449857224426625851903491569343265356656034756203103663263716947379314064735355145 (-58923829018078994512929/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 842450149962830159955351783214399485148758277442934353840256387036353773024961949560646472784617712211097012585859972098932573656953487772616249830693253225320650122604772371417884015409405983888860538246323689324909635558614664617549328383033610 (-14759432754882417120981/3875000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 648897408503381103076471843409983546338240401960513705959768881920175222236617166445008554174461520922557957484113560715947270940988958344082560806804294949253651703744978950677128838662399280403961547110549568189531786173439919248529113710833792 (-59037391972415140901871/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2179461199368875226328822422991175552003490082148351571314198731520465414754942956109102478201215505614852951870474637792424292560671625253186517547236142406750407122661763359955106196663796127596967989340599023595821018197157255549862672029511810 (-7314025885337228331717/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1781385374079733016991920929611239524907771154988826867128843683255031592948445772397156425442979295619741704493341327262174806219163582036199619771034984354678255231633497667062854886527081808998749566345805452671273186751471440284492108190171266 (-58237134515921986165791/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 83292409035780704871794512717601234743639816471495674147666281076166073065534712578912246095681083318556960333092023061626212230660122778247957024358010342439754810573721570701677970380748102288549257707217463893782800230565500019465891011383556 (-7253544280549291008897/1937500000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1335574275342859320586732806638560479445036889290426894245001480325444363747452809890046459506583167445263987164538127289126239936883321104117059268509636861905792949404744639115499084519809307294367850802619272452030707613854747099645514137088130 (-14652985875179523526827/3875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3040833272147647197079701512299760228687519889293582701354787185911073186564296002099383968991057863504652016650460130014949287231622621905092735573213223077149212555744487250836106559053413036821786760948317049421691981158285906946118732575363340 (-29578648120066699701507/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2166874723047392941599976280420173692187966929311868540458363610639445934525634679998144158052373749105944827439642016813401717093910440644406775999715844492283718832332745902759397416559879671127339262982472948597753180362084639963214652191035660 (-5846535839939550044949/1550000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3217203347868437286895883532368313640431159188740758288408805114288602961253103491233235993339998111137225080064204580604531885398478531791767196659940717901891520409808626491677151115599607602020903648772220028600910137024204088739856827320414337 (-58194898529490401383821/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1802330727431458006366306329198233088051291770615985599284340264544790208117270971711063869422960406180936824029501391051840196000933147358215639996565317821138833704558336920219570917087887685934375732868133053432072098869649174517794930657337602 (-58929542356278095716641/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3288632525007740533767372616443208643068679032754504419078883842801217862491709936412030614621209628478925242987200366455809823544034060442656647330626210624802955119139873103951018735881623441372381684532197142443993446823918976264188768093933826 (-58709955820316479110747/15500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3212983588703541938850451513253169116383064416034142747467990833965191875753246715694530572679016020222582984224235403120188473901855402222021731651455142572516662335230890392428407843833349559689440418922989753245594136481345810390956027520237697 (-14339860029414105227541/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2554675971597271044884904281942402575097479661500671740574101097203754491593700452944220494616424045028181325048406928131505626089648148150902976857920649333535317526697817247964340906964357054888204393454805125522302883078923658495443606032822530 (-29550884942694795847677/7750000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3276116505635636686843720822303126767893669437797083526807817234077561818922878561460475890712558671949220967555193796062356698977309250471318481627455767681842273344371185368411051127933791890335064723171749142594982988650167475697509505842770195 (-29243256879588323497467/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2920581883114190108004318886412330657694277617236665510032145243559210849383675646400980535259402727252328235583136375008546604866744397142200514877897830680716557383739557148005229606695396409775183899783973804666528884347605474225559132040741141 (-58825186744109188456041/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2458112104757197683433952037238707245129299026256896850161348354632841053218126238134704907904583729221838862888483671040459768603778912356646073640776472330408529413359576921276338314676042943156431415135117257882950819227892736307904598786986241 (-58671543000999184347057/15500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1996618304918955141874029282794324451191075350271926222846082842356522475806739412707774957334658000852342203784618763094201760354131965304020856538459718691942292462842421794990506226190728425030886183953903819270396400842215050814252576036872321 (-58145425094746080201507/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1640549798445044315583803926089859756702626853020244161795583040528343512380993851787567205350663557210155161670482235259974800063159553021292865264519856716335978706886830066875236878202958139619566782921890847580822838144436299164212544688406786 (-29576596712129039922117/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286439217104088082354647761572861930414947788727760400481179947725202866652131609211589609201890726406549083052552475149138280776686427924332488341084794629190187166028918746948435839923807074777249578544383810775754042367822288706468069939888385 (-29402447027375639806149/7750000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2329393561599757357476385112387993042215376447998561103606736321877720691527975359149170042748460446741290973167548583501583117865161680659085179109524973374798313461573970498638288206369297582347687297476515278452553897985913370216843950257041537 (-58550487479442461027403/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1418435919508923521237118707149648441539174920949217816448432624285152699159208736201200919853968604590424532482241858961679643630702937400533278659117101492712211422943829850569409276565881830183463606773297255760762515982008675726860857870721283 (-11789268976656202751787/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2516111223608464943164425941472897104990661308839941411986645697103993466617939640021864903691558186926473293777703906831185228202401143581718046363697754691711231781105693282622667981695669663196728837823737952575097991770568017733305393461154050 (-7355588147539694729607/1937500000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2620063641144139740811572202798872439000607892075148240849478005263734534012009366861536107582540463943162270938837612698488118517963396107271056171117488977478963726098123651460257397429905234713171565201506087634110322287001765643860348816629889 (-56831769861496798118637/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2140448913005124927666406201719220223581434030567838651855225281561542763224346971656888251321722119443127431229696578263654295331350851527080852332853462408139826395522053260811623934859765151961117387116966071368243374275912430644623143522943235 (-59079513195361570101681/15500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2919434984631734765776255617639546121723692193521909924430761431298413381643108809258650076412593599813742098359342600454188995310074325991770595659328879076232552166911356476721749322875863678654734888869126284600931811146245373819592167383388417 (-58831472749979318247117/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1874622292421769982749052436822620488931235606817781531493998082695905228102211614128179958465066548557562364399559034879585097982360664171509616240361578774115016512230614522602442894054352586642015696302238903773337346873998136627913419810951425 (-14653822795637376435423/3875000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1870959442696677781337089911783874126820594404142095134112132302569182593491263099002148861372201199839644438116707439016220965946336887434148302087586272844967793219109467729986204212629752963024415933928432901395354341853118682494170670060355715 (-236828908519980072003/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1141704881338643034709004869478830648832628661153569348673325089977928806420450055427607494186906610942018500662742757123939275683885915484140510562350674064696434296953139951070235395846182932791530486318729880729221113061764086832569386386309249 (-11802951102979189880859/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3233654146929224446388057899134870970847338370906291265466641565072906806881132389044563427129946213365783458502076379725982966094218935319752099597776025940415751787676266086653644175586977487699765068074283985456281579407577225986443998753681539 (-14730962818318971036543/3875000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1744402456233539531721934314093346380828417418499937219909167029974272899123671806889418988730200035325051014379271035802086839089127856232569345167872445559660559514718539281539929967852707093066533367387137176433586125473991891098203699967287578 (-29579484355661623760673/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1303701973808566602867185758857941671141288651554314504233267646850551036508599921964035718094492261821706172003689827999836356613909577560272015777497486952638909922037545671388034908513715536868263569875576268754637101770340523341927579113394306 (-234634893666663825441/62000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1221485199569569983217739034878142021293217495478224718191737548961186349446467294150723118918508731937885040992166331734334838798648695100705787484523403669537846298518982302736246968527800858846863547332074625861188703866072094381636057837572378 (-7348520637528946966653/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3231051172888851880408429403738636970895980131069613066761513275929488802569963560196500387339828887864786166800453550686672070850041977051582898089759478478327160039217724907635876391260180927073148227307119269839480365271913434168502414052647043 (-58870604390526046294683/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1130033798373524627353733420188632180416591375949262544411318056195598443174704678834688778629168851957769268356305702671694359174643881789710188554235281011281635662201468638530642211700533980845460529828328838835848866365732245340210795393311003 (-14787141759037079472453/3875000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2370488977347429470016173058960260655411192664928836903455303670640118078752147196429837468572634643063449714156775102711459669738230312881705062516066833665809377797812220303742271677278544026226100794953048474036723834831756607347103412910747912 (-7394237477703722736513/1937500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1457017155205291881338079413943731175626463731657780149637135955069564021149955128428689582551662388413858177831992985359342672120645910106258985089708246149807269260003639609395080704333784671598310788745571624016482271480412867409061189586333960 (-29532601365060402879303/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2995768225917106921863000998583525639347868624153235621240471015089754285806338910120830424870847730510220145968481704921888547896769754020235965393795365645220676476291086509139471341975176751734047249081064336096765323559045479919315964973396247 (-2361677578664963553057/620000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1164101439472117619632626790246635370838186831400836706241410355929975436252297393307461424150325219612535305799153920214333203261369533922373275415876605142653211918223694687023000753451594908960071605322773482847497512267905040203294982092935433 (-59144190819321996897081/15500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2419637218681647013263277563894062135230577078900966533343242605073213567035071108947732719200495999887153523648909515170831793010302206104727553663998860193473626750707230829609209293586072295474113200554442610043184723822036835147603953470046339 (-58991417651523282128313/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2488444042863632911281805048061806545671161682000976494592655243307021158961474196574804548273725004057283684519779768609993300015907743499341868547610043457430633762988077560218801493966742047943148774248009838826602432738237432405346886812393600 (-29457858833883814391187/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1161643859402699090529599317765391251662563737678432257934450515707009320788792432094788489305353839372212582287140792673954390471250974283709037186190208431718985056231365492721476898258744128504582412656375069098357738414811801858437408985465117 (-29476750858036001143407/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2381755811937554464698888688242405720134722111340799356548224368746813545281119696368363766364232870974258639665608099310037748439441457216946256813460282044508707904215120785170825317296224974339672744305510128071294349896950610705023468430237827 (-58279187471941374174429/15500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2549985961133269749839409743891948704304466010961580953808280474500772661564796308950342547578350066659641479689950850099615349282371256134849434791830084084197692242697615820832434788243343921094347947269529927890503968017300652634553490567671939 (-58494951585586958698539/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1645728345153979938465293285747962850998975236012918134929894313999013396465313835692181982041374108011663753779551549363347715296023404609632436115644383790118230718912868447766559078793205624007153934469406575851850313522743875853724264721031299 (-1176266666723768269407/310000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2774308750084938488003506185375283856932769435678545096893591923253351064868266325775013634201838836995818397799753392375713755320543506330205271107643860562126428279856503356869500833323972663701327650555603483058084720473756146818031227296379011 (-58193023475158884515943/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1731503494876310051057513394129768404541855745878740836497785266001219242813790470694174864012296648609819860326073129826095839563038639659593825508854710933023502181737711057622676189267614254840731584099991171621553498346736963610983450064130179 (-14745643977518935613871/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1237076918739633176465944282693841506570029515647819359446308504948329435093440371231509027050152647604906325011402825601303695925404720813608894194657978861842697820893769784054123737319359526496884375056544890134021383367496915475252520213082241 (-5908840955812966051179/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1794774851248681654497485257214128998874278846743198289278416176251209951335845804651720748996598843407454907976768423254618039237522497319945210053088457718277691428297250439154096812662217693185277750477423481038946933580244822914798658348789889 (-58808778825780043904961/15500000000000000000000:ℚ) true))))))
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2213181556731399633459204735098599400359515410525881308928282829746700365496000375257744068588195425504370752410570683279078202862469167738724409570094770922663840416608049263349181303310174088245241514091161266007608049419019849317707839840362760 (-588716210415748089969/155000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3039298118106065185827680255122082657445055435412991455818032055024605048565471315727049126718389575883062519721325627242642246805370505013476382714228770561202941439648177076995932392387801398394455786843391745436303719859672782982416980101185667 (-58668944961796845901347/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1809490091177860722261996711352761135286523011348222143797060835707743999265002700824033784824210184100584048965274422911387454082157358299756720490358602346014872153341130323693850674758827447820232277643088398121963224889811442281579476993831177 (-1468738565994224574993/387500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1150725246238172084301819436533466374714678736298545770613114563880631400569414872729913346081162381142652249896919136613896131346249147843048558291551226023628664835300209240569487387045956715413294306360373052092971513108215066059725224303096072 (-58750253450278999706163/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1782711683825523460236096799327076322238372048571992972146751883793630754164583267680126953645171141518587130518128012123654153651716778318475118219932180936930698470710138590090643219892119514989662184220232177577258346528300839245256668932673800 (-58856103815142770933649/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1056878412950977848406845440032872459776341381129859942223574911641616168688698478023777587215236790886750534120049971503864582854161982802090209572673836277259202065420039662416058924281213368967049939455096819403177045631950993488518458765332744 (-7341047837596804753173/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2185460224416231115943965524314718458527463420035175176011375027479896704416894792763863505718481082645215092245584786505731547443086213430130720532714089340103336922339282305065704587967073071853040617206009500235412239410031121515776700966015255 (-5899507840498753463169/1550000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 951014853919272838044490694176153153241026034660451338255214678870931680874906372537664525265578627852141980232447413430979476212971182645695588837552693351849755762029328297938254532519210368028459541569718797291093429136050064971651920935747849 (-3686046878204803123557/968750000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1817266975573383462405780551490103668659991411209180499929827253963270332223729444882946556835990219260639732076567528211736353917800749337990564885339003411887872505414310426538657867076879498094459948445600206054241479494010294850972909388386570 (-3674607850950793224117/968750000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2103746364328288838443617437479110725063020120007786425896347295602450939465807246084769317760216360572340292851164218449146386522025208668193015651787926156947206778914663589258740994908218359625584105866294599468224593626094059317472448052498712 (-5916597581604340353399/1550000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2224157551285753236075419620164244018309693175427849460253417444178236026923221365418124794718277505971256255701114976152154568719211813401587578599703917497892755270435332656237181726980096731039289110487015171799130158027169472090890636336894236 (-1889455569585563394207/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 908913557775628352123991655431393135259650922227283440618703528840388142517988092038602407665953876560581236545705791029064349063506790073188590145675108585633994130050060421280324333515677010227164362342333229307223537330329207846594826795925634 (-14655203370997930349913/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2263850496060285140794630291781776030598578741029486153192374744197950365977839488942730416925745744346491477189956585248373928056550957011932395304873256595831003587362459664995972926756566762229391637318472656059474501529572136841698474205294862 (-14559036622257519104187/3875000000000000000000:ℚ) true))))))))
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 756812840601354269303625656495746445257068100799963303676513238572399780465341671483599352248330426255460182301183378256833598437209170254760302305513936914926358445583537457455923020729214670336079551931724403261684984015268435837003743523160194 (-5861590602607176786723/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3154595875683040017113367928690053428510588086200958337774386140685827149983467025033991364251713124567384518114631923362123804836723991694628091785707279400541568856848097748504657979725682036754710290933137440138017341389563856021661604205535362 (-58580483881044482952819/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1226224360593082084053208987203573257096378477720498347111409228531630570491596342855969669271967665043487113695195263933351428772425134242430375607362724467332555331248334226472030909104402207619863073738295600481735525628745434480010096955154562 (-29384708153938068226203/7750000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1016499131534624704068076262550809565157070749656176934109156131430529546201601567413627838493764973028994175183445170195377110501428205488174048292159793936615948259073923665796610235177749742353663565194563341134915703171067735487205191372312866 (-29506374151358039616483/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 907921925051119756922819651719047647365944539455136294217183783359522303728502879570213901779770737874635184077305860268767621924461199809063588612488953898957612300396054658854057247838445538698775212890513695828671088322675690644339506260287779 (-7295961188289990394269/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 965036646394364034611586425095136680346080242985763970418311289262679665944105636738328581754070851504026372589548468590651255011428843426211997003617124648920006654219420451558618368749776553995274882083634955931981444307027543223611171282104608 (-29150867422330469876529/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1530076036747081811256174988640315089174532685691596177011821100268452219424506437118594318839085957827022032530373162964989335626332961459592331488690868468182501225492942205012710815205776409607008398307759277304274543305609024246524970040623372 (-14733013894672364260737/3875000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 505753553809935054944123431989682680217921780434271344984575901033880262237942809105642150077742165331227223860611011192615548249425236129498458046085154361676874984851324381282829501807056841168322619819045579596331927170337544218912749679833378 (-58804021130754466169847/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1718362271010330146412396467226435102218324581676348608170383949194215853329586255767235132728175286932938027878927977377357790771749149303267422282263836207132366487017510712462931044002573636806605777460844353424370011607771677761277822357643554 (-58829347145117621346507/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 632194839803890138886846605747512442877676253701267428406660511622355059147343479735800178111157558945224845286337083984563900873282475798502972217409895606093632418846542418375757696995485416581092094979897734091661063514263518435804351113228579 (-59093290766992601888259/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 753625685984025739950569415878581664467988645765069444583310018922948536124677500171651742082153314402189625461566000612762648862011970292573091649272027874841441681342814978593887534540606945584746293277516917256068163001089754183476443646439554 (-1845732861210972410937/484375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1558422729837714670504540460148153988182442656550843065208856118544164122125090383030656653672676060803320006622188868152413376642799587637515340802632213305014692764823202730187839387254786449596519746860587690130130298330722293243492208723136800 (-59155509083725187434491/15500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1312115419160047059523201021485348515005518262521621074383269884048962199064855737289385432008949819959183893742226493464358764158114167656656820941128148565831225927783472227157629163373422409587545611042566480124918438656700682630661804082946178 (-1465248204180548437101/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1458752453867585925761911919407406590570228259397312703658048920933826636487678929198498247640941668329012298308812517997693424192492720293246554279363122527193700807512592346343885755302730966668172007945002648234216623259618021861828921524801666 (-14742808559747728892799/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 708437281486477232242970156267170971341797607974189872102092893967541519139498391534500878490303771742068356969774608459210281920371499318962564445117131688831058395713363075778973385208446243017845349098077895630918731986419831690833010379149442 (-7374482940937238640117/1937500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1200705374466754597192719779453855110329354994830865234897783998993510077123632059762775301055389350101068759938561614552786517941705864670291372936545701963752245286169920704512036901352723902645123864148338623994042229670057012316114365391823116 (-5908913143216480546593/1550000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 643750430675276712503276808632751179277539244230331378458768003452897403312170134256302155586591830488321223260819089015834527831278734485411814001808777920793840816463261803275961606861650670849111509499778214254544285536090320581079201279422594 (-58574160808860336368979/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1974990678246703818509525438538812992183925722270299936123520421447188278236283857054559109593838170214480630788161075872461981965245234120423874289753516705688932884943115103478211389353952530745049597352495450659653030635305331956082459354673442 (-58527085829288077687449/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1452695448350981829440525740919494710417511727243900588301612178578251469552542955232663787984725948361043208770055756872708944299923814147479594435152721116416032243879110957942012181054648056904731499923420558757250097126178222689669551274086691 (-920395260181700326131/242187500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1871982383832702740288087338655667606169795516385607043196646598363994482019062051472952027479413258891606468323027206924351918257859637534766017998210170114054306112587019319471439027721412221818649452532441109437834214925369122797772139179196704 (-14681793417304947959163/3875000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1485535028728944652860404469865518183550694858428667993776341771615836554910872310077864871354308400093953222491221726120066509786692890874201431347472848760888786813272134680448947773134782733825070587298778152862464730452976694906721733345370242 (-14651911205968043076981/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1040976995766824966666657556171256312154596212890658470311716778554124721893012151795299670058943043198829417936993550427103079033398467967774531393926730414737605480455916386179881986584289377405832221829694183602016719698568766492929598000955522 (-59139930503662950321903/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2207746343560661226733307227775423650040148043887663154312561620531634875111322527835003369484083729367611389446065779763099775332688848693171321434367318379136483499798413765324150183329022553341922925440792552841315873784759495688544942685405314 (-11495693382403806092481/3100000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1022673009632324225751301645009097751899542549288926946116514092521150033578680019493334881993742692032788167609163581055771797368834633288431269233438913360551649400508957986329302109886428090114497788781320052813596050725912287279834113987592322 (-7371345024779879159493/1937500000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1781571062653529719684435078484303983792514253069677523156134742615537609735424972346002116184797832525726454719349776458580847097109012350554207700874156861577196752889709562170085105103335490462586025592677277969428436139289029535747638590722338 (-735291201457427704329/193750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 628782691793314419967215385031404981732005936666114806560413208571376795147670592828731761285812002169098003742561930878277141456866102178599932977631514577848183853832559709048583617303633645409569805877574165610990449519380578913811232857284899 (-14780702801323267244973/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1079545338232160979148158319891379817139439134414099836049270412066447383084045433566257833861383089790069333037338646083862666364369265475791515583508093158678329690330776833750071496328697947422436274912781669166020407725664264425572603508527392 (-7360844182894054842633/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1630220418962160348135774556464838269126976742684688991065599077454806890042729401019768892274206195518151136182399793052320828170465757452271856161835232068326986041954363738940727267158334085346330481226309228243114450695971992818475364392653068 (-58500729382070330863353/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 802013695532100823060817206052935315262740611480819560308710194260132625103792608584220971981600041306296636916818663721239850063748401695306097904506601173018910008004909791986315307685980268396924498211270977381613504758462099042462109709508738 (-58861586069673640060947/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1624350586694441535820260272403844009910253649489571588888972974302160270451326480161116388178662548027970534464056301822014579341226438739311493504666198324141110118341579711428320610097804220251684537687452961246244439572962441435415446778147103 (-59082752934197773539819/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1399290721678625002477168847764775185155421700246654988973417189451323758393573262436321278182057477049449732966979214901699874447510462471072573592536818992784437766199931561984165278274053140181804748074245304688977971653091051802479409558208800 (-5868604027936475465793/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 626550990712809945069145920638140925934406379459732187157056179848522069413693389365546086987873754043829132473235284463685475867045060855020640217213002883931365048465778962263797779307905076573149751099386825940166949150289424512464008405078284 (-5903978757797002677771/1550000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 803516160674803161874172215824083806345913380202534747810187632761001226301651415909142684448275511516586676570584801051218434342199796764558151443422449614982002229791569603857806300701939191935555100881005484776939788941382330709879169926430988 (-11833297585323669392787/3100000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤556) (j : Fin n) :
    Fin 556 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough448 : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough480 : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough512 : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough544 : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough556 : ∀ j : Fin 12,((model.core.support (supportIndex 544 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  have packed : ∀ j : Fin 12,((model.core.support (supportIndex 544 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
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
  by_cases h556 : j.val<556
  · let offset : Fin 12 := ⟨j.val-544,by omega⟩
    have atIndex : supportIndex 544 (by decide) offset=j := by
      apply Fin.ext
      change 544+(j.val-544)=j.val
      omega
    have valid := supportThrough556 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 556 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1380637888992173306423848003464203410513293406879767658293281338039084037077309369210696837189937520885183442838277611402211229658680402977255552160919360759843334240561061943768303456228625076766091301393077325095623521479514798150108571960365312 (-58938165315625567027509/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1078583607384874603602362224168345441640756470372634969828155545729984569786227202096288641072337518255255615827728729078585167547114550374575190008443663065095050725373802001904363892485441851709208835737073594578459939883576187886141905275121922 (-2933077618833478311981/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 785729987536106166427524974103139814835726363962000328063295785660712395718505962539261662621710204833422676520954629667876359814544387364087273423658216281688496358326496222296067525710340461026886344789465901935459393859829521061425146453078275 (-29576913103893395283669/7750000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 556 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 295427682513890825042968629905740599362070106657900151950757279184705545453093696694902133638302810833668481778097320585602399972793089840790959917385198974827369882808543466076933492149036656504046817855140359340638901911345025522435939189608704 (-2946458914705308194373/775000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 561981325045880556510460155551315850626229938821347237951373363937092793033167881753937103199923395538406344615858678647591768259558105728556864012222481050509832232145766380508126838806827364996458509749619831783376993482428947830851779975045379 (-58531696119656923612833/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 351661418497122010540743697692276563672636746205365399773843695001642287642888910101783164275545144476422303181633986708699952468848165388813297746965872277018690228892691649126033820172291059416895222655865904430624647374506235968672526109835523 (-2958355100383026993333/775000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 556 37 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 556 37 4 :=
  .leaf (decodeClippedLeaf 16 590300408389253193137208835786776426600123742506621720620142105441785397806829689169477080612778429548692063843306430351673311234249724704174261800450786438303764205383985005426384549482599734755576734000735280724231374952754326238656122355880193 (-736719548725469464407/193750000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 556 37 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 556 37 4 :=
  .leaf (decodeClippedLeaf 16 26261975562477858809761643195045712850580492791608485103530800264719097797089001339471373982834246364964617700825689538301162257466322005792106134890143495442476712079511607396783712659945667614565708582953598708252804540438833040753014181175553 (-3697259983877762724357/968750000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 556 37 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 556 37 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 794495926009930924214729646943620067005013897355841577791166896077983533138735997168533286161312004958025971857391099201121141101676882216335597974901645868984153839477732415495574308600436176977516939817293285672008308370454374404317940090327170 (-29419546810629238027203/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 615289131086578181033241888731839243200350638912378476279027042162509563821692314031503214205520746790844037689992249870838557601669158732718074082948750358986024382234976785478784987717852043644346402285750357349738462644925059934148500132090120 (-59159307695590361030457/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 646551595816507525855077405118039902098870459742471504639507944095545069262145441649841329000645071084141277786686819512938687937418796323148107905363599652614507725593575632488632954627171050361558402253483517183750399537983705453667567943360777 (-3691700270340409642089/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 980064058796114058793182960458075655436211650970890587857739988250521687968226079520245659538106487426168493355468564772253700505958658123182236961363364425496034279154888579965775433563249618316445725189050042320701581942384110010696939734360194 (-59047149092919869521803/15500000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 556 37 4 :=
  .leaf (decodeClippedLeaf 16 663956572114481411963735523172443655933536279684310665435149563143397425152151156081814954983003681117295887572452232550745664124980259723702449389685111102342046722765925186873061447233632414240130881640151915042432528377840171283980720767074570 (-7365543435206639931651/1937500000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 556 37 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 556 37 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1188025858506388694343661224860266970527966904293875702514786515216387064460148378167660701424720896228489551967475237794237703682906474181810265990314816801337906238909480610968323077054821124812135633620360205801016037728861541342725435915030792 (-3645369473461623551427/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 673542467988099137082774881823905121430865106743878133877787914561908043399265933996335988826400573893965706544389038283670729731530925597012734278194579076702921536254750959261273178302696170395854996245271743228955597682489502391324290748145928 (-59156236308526028990883/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1058311150458379981586046339684305075169080123935017523954472341533052978660651611355062874326587676929761502811979102240657397454725582700889762236570406639946605938449857224426625851903491569343265356656034756203103663263716947379314064735355145 (-58923829018078994512929/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 842450149962830159955351783214399485148758277442934353840256387036353773024961949560646472784617712211097012585859972098932573656953487772616249830693253225320650122604772371417884015409405983888860538246323689324909635558614664617549328383033610 (-14759432754882417120981/3875000000000000000000:ℚ) true))

private theorem packedTree10OK : packedTree10.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 556 37 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 648897408503381103076471843409983546338240401960513705959768881920175222236617166445008554174461520922557957484113560715947270940988958344082560806804294949253651703744978950677128838662399280403961547110549568189531786173439919248529113710833792 (-59037391972415140901871/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2179461199368875226328822422991175552003490082148351571314198731520465414754942956109102478201215505614852951870474637792424292560671625253186517547236142406750407122661763359955106196663796127596967989340599023595821018197157255549862672029511810 (-7314025885337228331717/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1781385374079733016991920929611239524907771154988826867128843683255031592948445772397156425442979295619741704493341327262174806219163582036199619771034984354678255231633497667062854886527081808998749566345805452671273186751471440284492108190171266 (-58237134515921986165791/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 83292409035780704871794512717601234743639816471495674147666281076166073065534712578912246095681083318556960333092023061626212230660122778247957024358010342439754810573721570701677970380748102288549257707217463893782800230565500019465891011383556 (-7253544280549291008897/1937500000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 556 37 4 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 556 37 4 :=
  .split 2 false packedTree9 packedTree12

private theorem packedTree13OK : packedTree13.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 556 37 4 :=
  .split 0 false packedTree6 packedTree13

private theorem packedTree14OK : packedTree14.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 556 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1335574275342859320586732806638560479445036889290426894245001480325444363747452809890046459506583167445263987164538127289126239936883321104117059268509636861905792949404744639115499084519809307294367850802619272452030707613854747099645514137088130 (-14652985875179523526827/3875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3040833272147647197079701512299760228687519889293582701354787185911073186564296002099383968991057863504652016650460130014949287231622621905092735573213223077149212555744487250836106559053413036821786760948317049421691981158285906946118732575363340 (-29578648120066699701507/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2166874723047392941599976280420173692187966929311868540458363610639445934525634679998144158052373749105944827439642016813401717093910440644406775999715844492283718832332745902759397416559879671127339262982472948597753180362084639963214652191035660 (-5846535839939550044949/1550000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 556 37 4 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 556 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3217203347868437286895883532368313640431159188740758288408805114288602961253103491233235993339998111137225080064204580604531885398478531791767196659940717901891520409808626491677151115599607602020903648772220028600910137024204088739856827320414337 (-58194898529490401383821/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1802330727431458006366306329198233088051291770615985599284340264544790208117270971711063869422960406180936824029501391051840196000933147358215639996565317821138833704558336920219570917087887685934375732868133053432072098869649174517794930657337602 (-58929542356278095716641/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3288632525007740533767372616443208643068679032754504419078883842801217862491709936412030614621209628478925242987200366455809823544034060442656647330626210624802955119139873103951018735881623441372381684532197142443993446823918976264188768093933826 (-58709955820316479110747/15500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 556 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3212983588703541938850451513253169116383064416034142747467990833965191875753246715694530572679016020222582984224235403120188473901855402222021731651455142572516662335230890392428407843833349559689440418922989753245594136481345810390956027520237697 (-14339860029414105227541/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2554675971597271044884904281942402575097479661500671740574101097203754491593700452944220494616424045028181325048406928131505626089648148150902976857920649333535317526697817247964340906964357054888204393454805125522302883078923658495443606032822530 (-29550884942694795847677/7750000000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 556 37 4 :=
  .split 1 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 556 37 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3276116505635636686843720822303126767893669437797083526807817234077561818922878561460475890712558671949220967555193796062356698977309250471318481627455767681842273344371185368411051127933791890335064723171749142594982988650167475697509505842770195 (-29243256879588323497467/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2920581883114190108004318886412330657694277617236665510032145243559210849383675646400980535259402727252328235583136375008546604866744397142200514877897830680716557383739557148005229606695396409775183899783973804666528884347605474225559132040741141 (-58825186744109188456041/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2458112104757197683433952037238707245129299026256896850161348354632841053218126238134704907904583729221838862888483671040459768603778912356646073640776472330408529413359576921276338314676042943156431415135117257882950819227892736307904598786986241 (-58671543000999184347057/15500000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 556 37 4 :=
  .split 2 true packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 556 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1996618304918955141874029282794324451191075350271926222846082842356522475806739412707774957334658000852342203784618763094201760354131965304020856538459718691942292462842421794990506226190728425030886183953903819270396400842215050814252576036872321 (-58145425094746080201507/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1640549798445044315583803926089859756702626853020244161795583040528343512380993851787567205350663557210155161670482235259974800063159553021292865264519856716335978706886830066875236878202958139619566782921890847580822838144436299164212544688406786 (-29576596712129039922117/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286439217104088082354647761572861930414947788727760400481179947725202866652131609211589609201890726406549083052552475149138280776686427924332488341084794629190187166028918746948435839923807074777249578544383810775754042367822288706468069939888385 (-29402447027375639806149/7750000000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 556 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2329393561599757357476385112387993042215376447998561103606736321877720691527975359149170042748460446741290973167548583501583117865161680659085179109524973374798313461573970498638288206369297582347687297476515278452553897985913370216843950257041537 (-58550487479442461027403/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1418435919508923521237118707149648441539174920949217816448432624285152699159208736201200919853968604590424532482241858961679643630702937400533278659117101492712211422943829850569409276565881830183463606773297255760762515982008675726860857870721283 (-11789268976656202751787/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2516111223608464943164425941472897104990661308839941411986645697103993466617939640021864903691558186926473293777703906831185228202401143581718046363697754691711231781105693282622667981695669663196728837823737952575097991770568017733305393461154050 (-7355588147539694729607/1937500000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 556 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2620063641144139740811572202798872439000607892075148240849478005263734534012009366861536107582540463943162270938837612698488118517963396107271056171117488977478963726098123651460257397429905234713171565201506087634110322287001765643860348816629889 (-56831769861496798118637/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2140448913005124927666406201719220223581434030567838651855225281561542763224346971656888251321722119443127431229696578263654295331350851527080852332853462408139826395522053260811623934859765151961117387116966071368243374275912430644623143522943235 (-59079513195361570101681/15500000000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 556 37 4 :=
  .split 1 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 556 37 4 :=
  .split 2 true packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 556 37 4 :=
  .split 2 false packedTree21 packedTree26

private theorem packedTree27OK : packedTree27.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 556 37 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2919434984631734765776255617639546121723692193521909924430761431298413381643108809258650076412593599813742098359342600454188995310074325991770595659328879076232552166911356476721749322875863678654734888869126284600931811146245373819592167383388417 (-58831472749979318247117/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1874622292421769982749052436822620488931235606817781531493998082695905228102211614128179958465066548557562364399559034879585097982360664171509616240361578774115016512230614522602442894054352586642015696302238903773337346873998136627913419810951425 (-14653822795637376435423/3875000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 556 37 4 :=
  .split 1 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 556 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1870959442696677781337089911783874126820594404142095134112132302569182593491263099002148861372201199839644438116707439016220965946336887434148302087586272844967793219109467729986204212629752963024415933928432901395354341853118682494170670060355715 (-236828908519980072003/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1141704881338643034709004869478830648832628661153569348673325089977928806420450055427607494186906610942018500662742757123939275683885915484140510562350674064696434296953139951070235395846182932791530486318729880729221113061764086832569386386309249 (-11802951102979189880859/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3233654146929224446388057899134870970847338370906291265466641565072906806881132389044563427129946213365783458502076379725982966094218935319752099597776025940415751787676266086653644175586977487699765068074283985456281579407577225986443998753681539 (-14730962818318971036543/3875000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 556 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1744402456233539531721934314093346380828417418499937219909167029974272899123671806889418988730200035325051014379271035802086839089127856232569345167872445559660559514718539281539929967852707093066533367387137176433586125473991891098203699967287578 (-29579484355661623760673/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1303701973808566602867185758857941671141288651554314504233267646850551036508599921964035718094492261821706172003689827999836356613909577560272015777497486952638909922037545671388034908513715536868263569875576268754637101770340523341927579113394306 (-234634893666663825441/62000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 556 37 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1221485199569569983217739034878142021293217495478224718191737548961186349446467294150723118918508731937885040992166331734334838798648695100705787484523403669537846298518982302736246968527800858846863547332074625861188703866072094381636057837572378 (-7348520637528946966653/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3231051172888851880408429403738636970895980131069613066761513275929488802569963560196500387339828887864786166800453550686672070850041977051582898089759478478327160039217724907635876391260180927073148227307119269839480365271913434168502414052647043 (-58870604390526046294683/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1130033798373524627353733420188632180416591375949262544411318056195598443174704678834688778629168851957769268356305702671694359174643881789710188554235281011281635662201468638530642211700533980845460529828328838835848866365732245340210795393311003 (-14787141759037079472453/3875000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 556 37 4 :=
  .split 1 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 556 37 4 :=
  .split 0 true packedTree30 packedTree33

private theorem packedTree34OK : packedTree34.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 556 37 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2370488977347429470016173058960260655411192664928836903455303670640118078752147196429837468572634643063449714156775102711459669738230312881705062516066833665809377797812220303742271677278544026226100794953048474036723834831756607347103412910747912 (-7394237477703722736513/1937500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1457017155205291881338079413943731175626463731657780149637135955069564021149955128428689582551662388413858177831992985359342672120645910106258985089708246149807269260003639609395080704333784671598310788745571624016482271480412867409061189586333960 (-29532601365060402879303/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2995768225917106921863000998583525639347868624153235621240471015089754285806338910120830424870847730510220145968481704921888547896769754020235965393795365645220676476291086509139471341975176751734047249081064336096765323559045479919315964973396247 (-2361677578664963553057/620000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1164101439472117619632626790246635370838186831400836706241410355929975436252297393307461424150325219612535305799153920214333203261369533922373275415876605142653211918223694687023000753451594908960071605322773482847497512267905040203294982092935433 (-59144190819321996897081/15500000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 556 37 4 :=
  .split 2 false packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 556 37 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2419637218681647013263277563894062135230577078900966533343242605073213567035071108947732719200495999887153523648909515170831793010302206104727553663998860193473626750707230829609209293586072295474113200554442610043184723822036835147603953470046339 (-58991417651523282128313/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2488444042863632911281805048061806545671161682000976494592655243307021158961474196574804548273725004057283684519779768609993300015907743499341868547610043457430633762988077560218801493966742047943148774248009838826602432738237432405346886812393600 (-29457858833883814391187/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1161643859402699090529599317765391251662563737678432257934450515707009320788792432094788489305353839372212582287140792673954390471250974283709037186190208431718985056231365492721476898258744128504582412656375069098357738414811801858437408985465117 (-29476750858036001143407/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2381755811937554464698888688242405720134722111340799356548224368746813545281119696368363766364232870974258639665608099310037748439441457216946256813460282044508707904215120785170825317296224974339672744305510128071294349896950610705023468430237827 (-58279187471941374174429/15500000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 556 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2549985961133269749839409743891948704304466010961580953808280474500772661564796308950342547578350066659641479689950850099615349282371256134849434791830084084197692242697615820832434788243343921094347947269529927890503968017300652634553490567671939 (-58494951585586958698539/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1645728345153979938465293285747962850998975236012918134929894313999013396465313835692181982041374108011663753779551549363347715296023404609632436115644383790118230718912868447766559078793205624007153934469406575851850313522743875853724264721031299 (-1176266666723768269407/310000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2774308750084938488003506185375283856932769435678545096893591923253351064868266325775013634201838836995818397799753392375713755320543506330205271107643860562126428279856503356869500833323972663701327650555603483058084720473756146818031227296379011 (-58193023475158884515943/15500000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 556 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1731503494876310051057513394129768404541855745878740836497785266001219242813790470694174864012296648609819860326073129826095839563038639659593825508854710933023502181737711057622676189267614254840731584099991171621553498346736963610983450064130179 (-14745643977518935613871/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1237076918739633176465944282693841506570029515647819359446308504948329435093440371231509027050152647604906325011402825601303695925404720813608894194657978861842697820893769784054123737319359526496884375056544890134021383367496915475252520213082241 (-5908840955812966051179/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1794774851248681654497485257214128998874278846743198289278416176251209951335845804651720748996598843407454907976768423254618039237522497319945210053088457718277691428297250439154096812662217693185277750477423481038946933580244822914798658348789889 (-58808778825780043904961/15500000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 556 37 4 :=
  .split 0 true packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 556 37 4 :=
  .split 2 false packedTree37 packedTree40

private theorem packedTree41OK : packedTree41.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 556 37 4 :=
  .split 1 true packedTree36 packedTree41

private theorem packedTree42OK : packedTree42.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 556 37 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2213181556731399633459204735098599400359515410525881308928282829746700365496000375257744068588195425504370752410570683279078202862469167738724409570094770922663840416608049263349181303310174088245241514091161266007608049419019849317707839840362760 (-588716210415748089969/155000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3039298118106065185827680255122082657445055435412991455818032055024605048565471315727049126718389575883062519721325627242642246805370505013476382714228770561202941439648177076995932392387801398394455786843391745436303719859672782982416980101185667 (-58668944961796845901347/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1809490091177860722261996711352761135286523011348222143797060835707743999265002700824033784824210184100584048965274422911387454082157358299756720490358602346014872153341130323693850674758827447820232277643088398121963224889811442281579476993831177 (-1468738565994224574993/387500000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 556 37 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1150725246238172084301819436533466374714678736298545770613114563880631400569414872729913346081162381142652249896919136613896131346249147843048558291551226023628664835300209240569487387045956715413294306360373052092971513108215066059725224303096072 (-58750253450278999706163/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1782711683825523460236096799327076322238372048571992972146751883793630754164583267680126953645171141518587130518128012123654153651716778318475118219932180936930698470710138590090643219892119514989662184220232177577258346528300839245256668932673800 (-58856103815142770933649/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1056878412950977848406845440032872459776341381129859942223574911641616168688698478023777587215236790886750534120049971503864582854161982802090209572673836277259202065420039662416058924281213368967049939455096819403177045631950993488518458765332744 (-7341047837596804753173/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2185460224416231115943965524314718458527463420035175176011375027479896704416894792763863505718481082645215092245584786505731547443086213430130720532714089340103336922339282305065704587967073071853040617206009500235412239410031121515776700966015255 (-5899507840498753463169/1550000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 556 37 4 :=
  .leaf (decodeClippedLeaf 16 951014853919272838044490694176153153241026034660451338255214678870931680874906372537664525265578627852141980232447413430979476212971182645695588837552693351849755762029328297938254532519210368028459541569718797291093429136050064971651920935747849 (-3686046878204803123557/968750000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 556 37 4 :=
  .split 0 false packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 556 37 4 :=
  .split 2 false packedTree43 packedTree46

private theorem packedTree47OK : packedTree47.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 556 37 4 :=
  .leaf (decodeClippedLeaf 16 1817266975573383462405780551490103668659991411209180499929827253963270332223729444882946556835990219260639732076567528211736353917800749337990564885339003411887872505414310426538657867076879498094459948445600206054241479494010294850972909388386570 (-3674607850950793224117/968750000000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 556 37 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2103746364328288838443617437479110725063020120007786425896347295602450939465807246084769317760216360572340292851164218449146386522025208668193015651787926156947206778914663589258740994908218359625584105866294599468224593626094059317472448052498712 (-5916597581604340353399/1550000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2224157551285753236075419620164244018309693175427849460253417444178236026923221365418124794718277505971256255701114976152154568719211813401587578599703917497892755270435332656237181726980096731039289110487015171799130158027169472090890636336894236 (-1889455569585563394207/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 908913557775628352123991655431393135259650922227283440618703528840388142517988092038602407665953876560581236545705791029064349063506790073188590145675108585633994130050060421280324333515677010227164362342333229307223537330329207846594826795925634 (-14655203370997930349913/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2263850496060285140794630291781776030598578741029486153192374744197950365977839488942730416925745744346491477189956585248373928056550957011932395304873256595831003587362459664995972926756566762229391637318472656059474501529572136841698474205294862 (-14559036622257519104187/3875000000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 556 37 4 :=
  .split 2 false packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 556 37 4 :=
  .split 1 true packedTree47 packedTree50

private theorem packedTree51OK : packedTree51.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 556 37 4 :=
  .split 2 true packedTree42 packedTree51

private theorem packedTree52OK : packedTree52.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 556 37 4 :=
  .split 0 false packedTree29 packedTree52

private theorem packedTree53OK : packedTree53.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 556 37 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 756812840601354269303625656495746445257068100799963303676513238572399780465341671483599352248330426255460182301183378256833598437209170254760302305513936914926358445583537457455923020729214670336079551931724403261684984015268435837003743523160194 (-5861590602607176786723/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3154595875683040017113367928690053428510588086200958337774386140685827149983467025033991364251713124567384518114631923362123804836723991694628091785707279400541568856848097748504657979725682036754710290933137440138017341389563856021661604205535362 (-58580483881044482952819/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1226224360593082084053208987203573257096378477720498347111409228531630570491596342855969669271967665043487113695195263933351428772425134242430375607362724467332555331248334226472030909104402207619863073738295600481735525628745434480010096955154562 (-29384708153938068226203/7750000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 556 37 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1016499131534624704068076262550809565157070749656176934109156131430529546201601567413627838493764973028994175183445170195377110501428205488174048292159793936615948259073923665796610235177749742353663565194563341134915703171067735487205191372312866 (-29506374151358039616483/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 907921925051119756922819651719047647365944539455136294217183783359522303728502879570213901779770737874635184077305860268767621924461199809063588612488953898957612300396054658854057247838445538698775212890513695828671088322675690644339506260287779 (-7295961188289990394269/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 965036646394364034611586425095136680346080242985763970418311289262679665944105636738328581754070851504026372589548468590651255011428843426211997003617124648920006654219420451558618368749776553995274882083634955931981444307027543223611171282104608 (-29150867422330469876529/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1530076036747081811256174988640315089174532685691596177011821100268452219424506437118594318839085957827022032530373162964989335626332961459592331488690868468182501225492942205012710815205776409607008398307759277304274543305609024246524970040623372 (-14733013894672364260737/3875000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 556 37 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 505753553809935054944123431989682680217921780434271344984575901033880262237942809105642150077742165331227223860611011192615548249425236129498458046085154361676874984851324381282829501807056841168322619819045579596331927170337544218912749679833378 (-58804021130754466169847/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1718362271010330146412396467226435102218324581676348608170383949194215853329586255767235132728175286932938027878927977377357790771749149303267422282263836207132366487017510712462931044002573636806605777460844353424370011607771677761277822357643554 (-58829347145117621346507/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 632194839803890138886846605747512442877676253701267428406660511622355059147343479735800178111157558945224845286337083984563900873282475798502972217409895606093632418846542418375757696995485416581092094979897734091661063514263518435804351113228579 (-59093290766992601888259/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 753625685984025739950569415878581664467988645765069444583310018922948536124677500171651742082153314402189625461566000612762648862011970292573091649272027874841441681342814978593887534540606945584746293277516917256068163001089754183476443646439554 (-1845732861210972410937/484375000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 556 37 4 :=
  .leaf (decodeClippedLeaf 16 1558422729837714670504540460148153988182442656550843065208856118544164122125090383030656653672676060803320006622188868152413376642799587637515340802632213305014692764823202730187839387254786449596519746860587690130130298330722293243492208723136800 (-59155509083725187434491/15500000000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 556 37 4 :=
  .split 0 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 556 37 4 :=
  .split 1 true packedTree55 packedTree58

private theorem packedTree59OK : packedTree59.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 556 37 4 :=
  .split 0 false packedTree54 packedTree59

private theorem packedTree60OK : packedTree60.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 556 37 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1312115419160047059523201021485348515005518262521621074383269884048962199064855737289385432008949819959183893742226493464358764158114167656656820941128148565831225927783472227157629163373422409587545611042566480124918438656700682630661804082946178 (-1465248204180548437101/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1458752453867585925761911919407406590570228259397312703658048920933826636487678929198498247640941668329012298308812517997693424192492720293246554279363122527193700807512592346343885755302730966668172007945002648234216623259618021861828921524801666 (-14742808559747728892799/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 708437281486477232242970156267170971341797607974189872102092893967541519139498391534500878490303771742068356969774608459210281920371499318962564445117131688831058395713363075778973385208446243017845349098077895630918731986419831690833010379149442 (-7374482940937238640117/1937500000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 556 37 4 :=
  .leaf (decodeClippedLeaf 16 1200705374466754597192719779453855110329354994830865234897783998993510077123632059762775301055389350101068759938561614552786517941705864670291372936545701963752245286169920704512036901352723902645123864148338623994042229670057012316114365391823116 (-5908913143216480546593/1550000000000000000000:ℚ) true)

private theorem packedTree62OK : packedTree62.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 556 37 4 :=
  .split 0 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 643750430675276712503276808632751179277539244230331378458768003452897403312170134256302155586591830488321223260819089015834527831278734485411814001808777920793840816463261803275961606861650670849111509499778214254544285536090320581079201279422594 (-58574160808860336368979/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1974990678246703818509525438538812992183925722270299936123520421447188278236283857054559109593838170214480630788161075872461981965245234120423874289753516705688932884943115103478211389353952530745049597352495450659653030635305331956082459354673442 (-58527085829288077687449/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1452695448350981829440525740919494710417511727243900588301612178578251469552542955232663787984725948361043208770055756872708944299923814147479594435152721116416032243879110957942012181054648056904731499923420558757250097126178222689669551274086691 (-920395260181700326131/242187500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1871982383832702740288087338655667606169795516385607043196646598363994482019062051472952027479413258891606468323027206924351918257859637534766017998210170114054306112587019319471439027721412221818649452532441109437834214925369122797772139179196704 (-14681793417304947959163/3875000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 556 37 4 :=
  .split 1 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 556 37 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1485535028728944652860404469865518183550694858428667993776341771615836554910872310077864871354308400093953222491221726120066509786692890874201431347472848760888786813272134680448947773134782733825070587298778152862464730452976694906721733345370242 (-14651911205968043076981/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1040976995766824966666657556171256312154596212890658470311716778554124721893012151795299670058943043198829417936993550427103079033398467967774531393926730414737605480455916386179881986584289377405832221829694183602016719698568766492929598000955522 (-59139930503662950321903/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2207746343560661226733307227775423650040148043887663154312561620531634875111322527835003369484083729367611389446065779763099775332688848693171321434367318379136483499798413765324150183329022553341922925440792552841315873784759495688544942685405314 (-11495693382403806092481/3100000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 556 37 4 :=
  .split 2 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 556 37 4 :=
  .split 0 false packedTree61 packedTree66

private theorem packedTree67OK : packedTree67.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 556 37 4 :=
  .split 2 false packedTree60 packedTree67

private theorem packedTree68OK : packedTree68.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 556 37 4 :=
  .leaf (decodeClippedLeaf 16 1022673009632324225751301645009097751899542549288926946116514092521150033578680019493334881993742692032788167609163581055771797368834633288431269233438913360551649400508957986329302109886428090114497788781320052813596050725912287279834113987592322 (-7371345024779879159493/1937500000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 556 37 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1781571062653529719684435078484303983792514253069677523156134742615537609735424972346002116184797832525726454719349776458580847097109012350554207700874156861577196752889709562170085105103335490462586025592677277969428436139289029535747638590722338 (-735291201457427704329/193750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 628782691793314419967215385031404981732005936666114806560413208571376795147670592828731761285812002169098003742561930878277141456866102178599932977631514577848183853832559709048583617303633645409569805877574165610990449519380578913811232857284899 (-14780702801323267244973/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1079545338232160979148158319891379817139439134414099836049270412066447383084045433566257833861383089790069333037338646083862666364369265475791515583508093158678329690330776833750071496328697947422436274912781669166020407725664264425572603508527392 (-7360844182894054842633/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1630220418962160348135774556464838269126976742684688991065599077454806890042729401019768892274206195518151136182399793052320828170465757452271856161835232068326986041954363738940727267158334085346330481226309228243114450695971992818475364392653068 (-58500729382070330863353/15500000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 556 37 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 802013695532100823060817206052935315262740611480819560308710194260132625103792608584220971981600041306296636916818663721239850063748401695306097904506601173018910008004909791986315307685980268396924498211270977381613504758462099042462109709508738 (-58861586069673640060947/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1624350586694441535820260272403844009910253649489571588888972974302160270451326480161116388178662548027970534464056301822014579341226438739311493504666198324141110118341579711428320610097804220251684537687452961246244439572962441435415446778147103 (-59082752934197773539819/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1399290721678625002477168847764775185155421700246654988973417189451323758393573262436321278182057477049449732966979214901699874447510462471072573592536818992784437766199931561984165278274053140181804748074245304688977971653091051802479409558208800 (-5868604027936475465793/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 626550990712809945069145920638140925934406379459732187157056179848522069413693389365546086987873754043829132473235284463685475867045060855020640217213002883931365048465778962263797779307905076573149751099386825940166949150289424512464008405078284 (-5903978757797002677771/1550000000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 556 37 4 :=
  .split 2 false packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 556 37 4 :=
  .leaf (decodeClippedLeaf 16 803516160674803161874172215824083806345913380202534747810187632761001226301651415909142684448275511516586676570584801051218434342199796764558151443422449614982002229791569603857806300701939191935555100881005484776939788941382330709879169926430988 (-11833297585323669392787/3100000000000000000000:ℚ) true)

private theorem packedTree73OK : packedTree73.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 556 37 4 :=
  .split 2 true packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 556 37 4 :=
  .split 0 false packedTree69 packedTree74

private theorem packedTree75OK : packedTree75.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 556 37 4 :=
  .split 1 true packedTree68 packedTree75

private theorem packedTree76OK : packedTree76.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 556 37 4 :=
  .split 0 true packedTree53 packedTree76

private theorem packedTree77OK : packedTree77.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 556 37 4 :=
  .split 1 false packedTree16 packedTree77

private theorem packedTree78OK : packedTree78.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree77OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree78 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree78OK

private theorem numeric310Collision205S4Grouped4Support16Fast (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (25/8:ℚ) (251/80:ℚ) (251/171:ℚ) supportGrid310SharedP251D80N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP251D80N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision205S4Grouped4Support16Fast (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision205S4Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,2,1],![1,2,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision205S4Grouped4Support16Fast

#print axioms solution
