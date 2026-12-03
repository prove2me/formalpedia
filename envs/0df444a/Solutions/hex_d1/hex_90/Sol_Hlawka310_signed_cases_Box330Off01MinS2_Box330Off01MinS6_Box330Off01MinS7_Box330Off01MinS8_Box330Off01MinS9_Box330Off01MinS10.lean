-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Off01MinS2_Box330Off01MinS6_Box330Off01MinS7_Box330Off01MinS8_Box330Off01MinS9_Box330Off01MinS10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T19:34:19.711562+00:00
-- url     : https://prove2.me/submissions/6dedc1b6-0d70-452c-aa7a-467874d45adb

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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.Pow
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

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
private theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
private theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]


/-- The `p`-norm is invariant under negation. -/
@[simp]
private theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
private theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
private theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i


















end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators







end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




private theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
private theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
private theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
private theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel








end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


private theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)





end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
private theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure







end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]











end Deficit



end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4



















end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4






end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction













end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4








end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






















end
end HlawkaSchatten.DiagonalCutoff4




namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section

private theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]





end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false







@[simp] private theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] private theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]



@[simp] private theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]


@[simp] private theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl












end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def offMeanForm : FrameForm :=
  fun t => (1/6:ℚ)*(coordForm 0 1+coordForm 0 2+
    coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1) t

private theorem dot_offMean (p : ℝ) (X : Matrix3) :
    dotForm offMeanForm (chartPoint p X)=averageOffDiagonal X := by
  let entries := coordForm 0 1+coordForm 0 2+coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1
  change dotForm (fun t => (1/6:ℚ)*entries t) (chartPoint p X)=_
  rw [dot_mul_const (1/6:ℚ) entries]
  dsimp only [entries]
  simp only [dot_add,dot_coord,Rat.cast_div,Rat.cast_ofNat]
  unfold averageOffDiagonal
  norm_num <;> ring

private def relative310Escape (a b : ℚ) (i j : Fin 3) : Row 16 :=
  asRow ((fun t => a*coordForm i j t)+(fun t => b*offMeanForm t))

private theorem relative310Escape.sound {p : ℝ} {X : Matrix3} (a b : ℚ) (i j : Fin 3)
    (bound : (a:ℝ)*X i j+(b:ℝ)*averageOffDiagonal X≤0) :
    (relative310Escape a b i j).eval (chartPoint p X)≤(relative310Escape a b i j).bound := by
  simpa only [relative310Escape,asRow_eval,asRow_bound,dot_add,dot_mul_const,dot_coord,dot_offMean,
    Rat.cast_zero] using bound




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem signed310TailRanges {p k A d : ℝ} {ρ : ℚ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p k A d X o s)
    (middle : ∀ i,signedPair X s i (o i 1)≤(ρ:ℝ)*signedPair X s i (o i 0)) :
    (tailRatioRanges ρ).Contains X o s := by
  intro i
  have H := chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_zero,zero_mul] using
    And.intro (H.1.trans H.2.1) (And.intro (middle i) (And.intro H.1 (H.2.1.trans (middle i))))




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP499D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230842063201, 10230842063204), (10463366462295, 10463366462298), (10697559688709, 10697559688712),
  (10933408543075, 10933408543078), (11170900123696, 11170900123699), (11410021815598, 11410021815601), (11650761280139, 11650761280142),
  (11893106445138, 11893106445141), (12137045495483, 12137045495486), (12382566864203, 12382566864206), (12629659223958, 12629659223961),
  (12878311478939, 12878311478942), (13128512757140, 13128512757143), (13380252402987, 13380252402990), (13633519970298, 13633519970301),
  (13888305215568, 13888305215571), (14144598091540, 14144598091543), (14402388741060, 14402388741063), (14661667491206, 14661667491209),
  (14922424847650, 14922424847653), (15184651489276, 15184651489279), (15448338263008, 15448338263011), (15713476178862, 15713476178865),
  (15980056405185, 15980056405188), (16248070264103, 16248070264106), (16517509227134, 16517509227137), (16788364910984, 16788364910987),
  (17060629073503, 17060629073506), (17334293609794, 17334293609797), (17609350548473, 17609350548476), (17885792048069, 17885792048072),
  (18163610393560, 18163610393563), (18442797993031, 18442797993034), (18723347374461, 18723347374464), (19005251182620, 19005251182623),
  (19288502176081, 19288502176084), (19573093224334, 19573093224337), (19859017305007, 19859017305010), (20146267501173, 20146267501176),
  (20434836998764, 20434836998767), (20724719084056, 20724719084059), (21015907141256, 21015907141259), (21308394650154, 21308394650157),
  (21602175183864, 21602175183867), (21897242406634, 21897242406637), (22193590071724, 22193590071727), (22491212019361, 22491212019364),
  (22790102174751, 22790102174754), (23090254546158, 23090254546161), (23391663223039, 23391663223042), (23694322374244, 23694322374247),
  (23998226246265, 23998226246268), (24303369161537, 24303369161540), (24609745516801, 24609745516804), (24917349781502, 24917349781505),
  (25226176496246, 25226176496249), (25536220271293, 25536220271296), (25847475785105, 25847475785108), (26159937782924, 26159937782927),
  (26473601075402, 26473601075405), (26788460537259, 26788460537262), (27104511105992, 27104511105995), (27421747780604, 27421747780607),
  (27740165620388, 27740165620391)
]

private def supportGrid310SharedP499D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP499D160N64[i.val]!⟩

private theorem supportGridValid310SharedP499D160N64 : supportGrid310SharedP499D160N64.Valid (499/339:ℚ) (499/339:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[388845764109928643566395644920473895568681269997257043343301401836387226747711864010840432133404106146697176368472933003950636872110970939823890481243340787851662428638147751036680584120314911871266747321720016192957765733772606806723591227118380253525493514275625905031989093265792990140995082368337909315927503713951429070290554242091336997934422903930231524868998229251475472022182052681757681772151754023245015,
  867754272770477641939035912846172709477940911742285803073136271639961632842729481720702161385386194881194116931218045169840668327356201936217587643349871070473175879431271174326208787327632723707490414803684867779113933404812050550117437696496045594225127105461328454381455213778899446307652201371733318116799820227215073171945904215528466410656175867882427769075438857261636570191409010666508523438081117870658144,
  915606381813354576088103955242300519348939325095861674079581474164015912049761972762386356336471057625086634286780186394703244143729131046221737350348029466382748360546639889603297869686375799014008911559159648436838772843847573545341308500160597652161121523848492753082148984629747864779392236227626919757915760310950463157476067094803582814943615090119315002344382113170544045367126991919848914324701734104157693,
  881588966859657189531432169450803236020158846596880568923932551995790378133562017885312714496940638552713707723342390292035588102717817896963753582413680621348385629474315619256915344125287099066654624471620536793891715716988183459647469524885362221935409798781389621710718289600488037177095953714608438224541610858669740890776777003466892734112206344975972677259464383078059751606078643643621335583034251060146893,
  986896707399484464977068530645411319547083252577734944665836429886193017813116213793272973154958188966062406260302834330238833119686671966606352525666996473262215635430957923671001766385103925528325641576379059781382298111583642422000477614112211159092414742999423980689732044669627868537831868041662938068000063566266137788621318908855341459240130559811742448397955772201619227631152231599225688799134792295163595,
  21412537692857724818336837814712742150997149996401140957574322804744146394630232721437219645402626122976]

private def model_packet1 : ClippedChartReplay 64 84 5 1 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP499D160N64 (by decide) (499/339:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(397087/100000000:ℚ),(397087/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967169021569/10000000000000:ℚ),(604713/20000000:ℚ),(396671/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(855163/50000000:ℚ),(397087/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9967169021569/10000000000000:ℚ),(854273/50000000:ℚ),(604713/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(855163/50000000:ℚ),(855163/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 84 5 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290609487099364099601634909489489524753602083685484703518569393385856156252606129542948320963491851743512364506672808661703734083192034322090270678493347817232489779512620596223609253045551875465546073901082679841688160019573429123110045766013184 (-2437927850448849985764723/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290165777623332133108111022802820523614987769491411242366183007182235321666441820524790331986866188958263416815181488780097795678602861456941327101295014583469973663919818429128271330176658966358963376501071683328036976453203387946265317650354432 (-4875198272448569024839833/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291585205148800305111247214578682406814871732021506843145591417649148410438287190523243298335248044058253106444363383842704658548652423061289092374638835244014460045821970710236695972971712801918959283684115392248637232550578071124359766521827584 (-4877301453290920926589833/1286500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290499152298044826331765639950186113712575711588816689897477379061646862365988091464582982207039218588516515185914790113080287646416723990739235063211898865902572013243357855061642734169744790574652603186548281477193097581883360138971789188288769 (-4875692168099324710789833/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290411113669986019741779517452509090254810362327292522321663476707861335978520694427075674146866707998960037940537120001416369598309923298729878704924812744749077696153744510306373181778253701778353055115144329874351511310533463760192795572064513 (-4875561837572673815185497/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291597421159616553673644408471909056038220509504158286428672494943427946819349643039217007340761438319355214853486089288580207219893245895916275104486255165797674124057000372713916071553133181888930912627566451227519790926915533236595865606312193 (-4877319686181772696585497/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3282387304364995725924258414356862723482866647981791268447227667613886514706014507481195925667806172709134293384745661967299360198639671315211250643598515163275431859675669287183275328841443759776081784912764486276810267572155899096336911568883970 (-2431836265225500264939723/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3287743126488892317434830830565042044967365369122691796873508156575167159157846642399046379576996748013893673319812695282643191883394728212506421196273372453196254677399860284932887007889434814945281401844266608134907180976760902981045887998775554 (-4871608406164605224689833/1286500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291153138651094597464227866632172856560710599478311584603372600674254113694156097825540299192835523766547550495238455148719229821626185903941740841244125733566087165879465577363874444948957081989485565145690064574169563623806103411594975366697090 (-4876661243221983500689833/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290795410095543376879477286447980992860885070326497609954535508191513932611055478318896790096617543798831518333235655307178544212075973562952019642605106515848780135091516375233786639165382675904617476231775568149390677892810219574559154425286786 (-4876131262140884064835497/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290931114608024945875886764997722786751797172985025938481959086665705556849983511754367530496574610797685579618582329851453489728682529396723432185740184008591289917504074622682697261265588222838498551768313418324819518789812942836046654324215938 (-4876332404127852563035497/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290610633164344472778875318051419935665020529862665675391920404890733457556198694254014193556053629772785585190468089377836210056087069889582845972171140068010453820125673639435969181227525663962983120985672572279545505579698120832221831493689474 (-2437928670914665254285387/643250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3282549342325100620662292293380966233969162721666206683515426996458365920855508807755356988113788514185715520415849150356726297461229828612516337914547387130071680303201710239018348440713584152930481205292595969887047698528487350064710750196867202 (-4863912661791643585735497/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3289769629843997784200316700847544741265982132333012830664237822072880061258318815363972278521385009844999710484819401229411125497736935428974496972615550898721598950394199552386891677756340925412886090494379595293694757415905480935781790293840131 (-4874611455769198469935497/1286500000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤84) (j : Fin n) :
    Fin 84 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough84_packet0 : ∀ j : Fin 20,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet1 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet1 offset
    rwa [atIndex] at valid
  by_cases h84 : j.val<84
  · let offset : Fin 20 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough84_packet0 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 84 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290609487099364099601634909489489524753602083685484703518569393385856156252606129542948320963491851743512364506672808661703734083192034322090270678493347817232489779512620596223609253045551875465546073901082679841688160019573429123110045766013184 (-2437927850448849985764723/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290165777623332133108111022802820523614987769491411242366183007182235321666441820524790331986866188958263416815181488780097795678602861456941327101295014583469973663919818429128271330176658966358963376501071683328036976453203387946265317650354432 (-4875198272448569024839833/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291585205148800305111247214578682406814871732021506843145591417649148410438287190523243298335248044058253106444363383842704658548652423061289092374638835244014460045821970710236695972971712801918959283684115392248637232550578071124359766521827584 (-4877301453290920926589833/1286500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 84 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290499152298044826331765639950186113712575711588816689897477379061646862365988091464582982207039218588516515185914790113080287646416723990739235063211898865902572013243357855061642734169744790574652603186548281477193097581883360138971789188288769 (-4875692168099324710789833/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290411113669986019741779517452509090254810362327292522321663476707861335978520694427075674146866707998960037940537120001416369598309923298729878704924812744749077696153744510306373181778253701778353055115144329874351511310533463760192795572064513 (-4875561837572673815185497/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291597421159616553673644408471909056038220509504158286428672494943427946819349643039217007340761438319355214853486089288580207219893245895916275104486255165797674124057000372713916071553133181888930912627566451227519790926915533236595865606312193 (-4877319686181772696585497/1286500000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 84 5 1 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 84 5 1 :=
  .leaf (decodeClippedLeaf 16 3282387304364995725924258414356862723482866647981791268447227667613886514706014507481195925667806172709134293384745661967299360198639671315211250643598515163275431859675669287183275328841443759776081784912764486276810267572155899096336911568883970 (-2431836265225500264939723/643250000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 84 5 1 :=
  .split 1 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 84 5 1 :=
  .leaf (decodeClippedLeaf 16 3287743126488892317434830830565042044967365369122691796873508156575167159157846642399046379576996748013893673319812695282643191883394728212506421196273372453196254677399860284932887007889434814945281401844266608134907180976760902981045887998775554 (-4871608406164605224689833/1286500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 84 5 1 :=
  .split 2 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 84 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291153138651094597464227866632172856560710599478311584603372600674254113694156097825540299192835523766547550495238455148719229821626185903941740841244125733566087165879465577363874444948957081989485565145690064574169563623806103411594975366697090 (-4876661243221983500689833/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290795410095543376879477286447980992860885070326497609954535508191513932611055478318896790096617543798831518333235655307178544212075973562952019642605106515848780135091516375233786639165382675904617476231775568149390677892810219574559154425286786 (-4876131262140884064835497/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290931114608024945875886764997722786751797172985025938481959086665705556849983511754367530496574610797685579618582329851453489728682529396723432185740184008591289917504074622682697261265588222838498551768313418324819518789812942836046654324215938 (-4876332404127852563035497/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290610633164344472778875318051419935665020529862665675391920404890733457556198694254014193556053629772785585190468089377836210056087069889582845972171140068010453820125673639435969181227525663962983120985672572279545505579698120832221831493689474 (-2437928670914665254285387/643250000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 84 5 1 :=
  .leaf (decodeClippedLeaf 16 3282549342325100620662292293380966233969162721666206683515426996458365920855508807755356988113788514185715520415849150356726297461229828612516337914547387130071680303201710239018348440713584152930481205292595969887047698528487350064710750196867202 (-4863912661791643585735497/1286500000000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 84 5 1 :=
  .split 1 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 84 5 1 :=
  .leaf (decodeClippedLeaf 16 3289769629843997784200316700847544741265982132333012830664237822072880061258318815363972278521385009844999710484819401229411125497736935428974496972615550898721598950394199552386891677756340925412886090494379595293694757415905480935781790293840131 (-4874611455769198469935497/1286500000000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 84 5 1 :=
  .split 2 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 84 5 1 :=
  .split 0 true packedTree6_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree11OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree12_packet1 from rfl]
  exact packedTree12OK_packet1

private theorem numeric310Signed330BoxG2S2Grouped4Support16 (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (249/80:ℚ) (499/160:ℚ) (499/339:ℚ) supportGrid310SharedP499D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP499D160N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG2S2Grouped4Support16 (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3084356037/1286500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12494430466437/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)=(12494430466437/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(14232853180157/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)+(((43460567843/250000000000:ℚ):ℚ):ℝ)=(14232853180157/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (249/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12494430466437/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(249/80:ℚ)) ⟨12494430466437, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232853180157/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(249/80:ℚ)) ⟨14232853180157, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG2S2Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP503D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229969035567, 10229969035570), (10461594429642, 10461594429645), (10694862744162, 10694862744165),
  (10929760849753, 10929760849756), (11166275914187, 11166275914190), (11404395391432, 11404395391435), (11644107011255, 11644107011258),
  (11885398769351, 11885398769354), (12128258917953, 12128258917956), (12372675956895, 12372675956898), (12618638625111, 12618638625114),
  (12866135892530, 12866135892533), (13115156952352, 13115156952355), (13365691213677, 13365691213680), (13617728294472, 13617728294475),
  (13871258014850, 13871258014853), (14126270390652, 14126270390655), (14382755627302, 14382755627305), (14640704113938, 14640704113941),
  (14900106417781, 14900106417784), (15160953278755, 15160953278758), (15423235604321, 15423235604324), (15686944464526, 15686944464529),
  (15952071087259, 15952071087262), (16218606853693, 16218606853696), (16486543293907, 16486543293910), (16755872082688, 16755872082691),
  (17026585035486, 17026585035489), (17298674104534, 17298674104537), (17572131375110, 17572131375113), (17846949061943, 17846949061946),
  (18123119505752, 18123119505755), (18400635169913, 18400635169916), (18679488637244, 18679488637247), (18959672606914, 18959672606917),
  (19241179891457, 19241179891460), (19524003413890, 19524003413893), (19808136204940, 19808136204943), (20093571400357, 20093571400360),
  (20380302238330, 20380302238333), (20668322056979, 20668322056982), (20957624291947, 20957624291950), (21248202474055, 21248202474058),
  (21540050227050, 21540050227053), (21833161265416, 21833161265419), (22127529392263, 22127529392266), (22423148497278, 22423148497281),
  (22720012554750, 22720012554753), (23018115621647, 23018115621650), (23317451835760, 23317451835763), (23618015413904, 23618015413907),
  (23919800650173, 23919800650176), (24222801914248, 24222801914251), (24527013649757, 24527013649760), (24832430372685, 24832430372688),
  (25139046669828, 25139046669831), (25446857197300, 25446857197303), (25755856679072, 25755856679075), (26066039905566, 26066039905569),
  (26377401732280, 26377401732283), (26689937078457, 26689937078460), (27003640925791, 27003640925794), (27318508317168, 27318508317171),
  (27634534355443, 27634534355446)
]

private def supportGrid310SharedP503D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP503D160N64[i.val]!⟩

private theorem supportGridValid310SharedP503D160N64 : supportGrid310SharedP503D160N64.Valid (503/343:ℚ) (503/343:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[869585247995104491467095588626423328940498208430334782011266103852199675541178949139572694284325221518036114640626546762873986751966996835634469235222727904895478970293792302989874541045736274360055495204692273938738212136265865091171028503777322124807260715754275014566852804047788036392474532203638678916409224684800569832942326031173082001197725553499373451151966700320288248390495134192846026907504086142227273,
  388315760481328029806105092440314388632071128932121285084749460027746635606203396845695956916931435647055563933451630955165411070184083912271882821205978364184217707979866177601296826919969070217303067213157566622105724985703755956546348424444009308070264471786054512951944408381821217972005864415957736200565271506855009752146728351032991448143531137517184071188473382737482576012674484750638821632904962064340323,
  831701989714955242873584146214994771707522125347225661254340336675744559326797280344886329523735536822821898974538171946918335019069387776333773585807255327040903086756851201017867903638409473623290480721985836867481832122891088317333965583027946365092844982254561780516693263528245085912820908637448834876799184541252812434635154171897593873569431975127513343855272438457891016830344995037489627344744059096121777,
  401467809350509392083068155894169172069910756805566582772856667965835097615047142263090425584487772190150034638877528030181263944787806863309399660565205607418682749066084761865254384907536294575960928404227526191132223774054868479149128127315745515083596260087187374981369157367189534742786452987962395422384682473478530944462496549537960832336983354162019735920783004521374922242752410824578433228291072471824407,
  926117056759050273621003945069028606848563196325276519568395901927664709574223801349799392812151397422988453088061652970373178975512749434580998923714298188065389872594641914471584409141348294124681975700901411421302122363692798205858172327675127871081449238751088643505019969461109207230676128252883963568991815299878342180741532114607183920272828327660779971993905183905432799299832459051323692782937051893953263,
  143481161806499081031079079478837189929774647709556317500404124263275715987997468209712475330395455484878615244817568515253114013900807218613390475213583435743759865160314843259104915412341521071077432472972065126844025012370119400421842068281422671705849028084848610855658027533513884]

private def model_packet2 : ClippedChartReplay 64 91 7 1 where
  core := ⟨⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP503D160N64 (by decide) (503/343:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373977/100000000:ℚ),(373977/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4984185638189/5000000000000:ℚ),(116171/4000000:ℚ),(373603/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819563/50000000:ℚ),(373977/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968371280541/10000000000000:ℚ),(1637499/100000000:ℚ),(116171/4000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819563/50000000:ℚ),(819563/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4984185638189/5000000000000:ℚ),(373603/100000000:ℚ),(116171/4000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9936809880541/10000000000000:ℚ),(580279/20000000:ℚ),(580279/20000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 91 7 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3334573034648841135150745135967888063124323961138074898069085814768042209076045493602032203954615322939002468922603429875409247135391375916116756406156499320415906474723527010515528814274264491433730224031486342371769694993742812476072797465944320 (-149420557651847357901/38905000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334261200786378564709924091985614609789715366012176921292989994412817023702914423184145825974854344144685175558132752678334624959756826960676809988492403449388078998274316545626820589494814264420863301655184956550048699194803587861789831438737664 (-747032913279236781071619/194525000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335807581055384763064647694952541789342945047224255168207409776134983252323497611501462956331757886810880174370013497460064750130738071434066173608413552903783209541339225200291947171607599821411254961436333999765098420261807307897480257241817344 (-1494758757589971093567399/389050000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3334549123565835928879776417021312829024214763750835457488426206625195767689813677330214351316776516482449906313145559458155249083889558350448004901581776922455776215940293845257372399000040120945452300368525718581419454323022378609825261448798465 (-747097422027206097349509/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334472493493720095173260544016197884631896715228296652449907663022840352835003123396317168135689982873566515667832538982803926160457579295307255042262794303544447452013649130647801804064315354335808288228365106820199798320110260342856093393690881 (-1494160522853756791983381/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335812920676317426947565539772001827427868854083829478064273678001007273062371166524110023747122131483065934775172052520827704061121335054146249537984470673478517528617861593560141028352825425706274109323541421306154970480490541390694983407706369 (-1494761165277061775711619/389050000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3324192993884425934962712005000920421621819087250440104968805595972784949046029596224225336204187108525961952247282616694997521429652763182410677277031390239818050952082766635826394991001044025130300624271102378170312389848918304016920478151024898 (-37238858699594959749/9726250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3332695311365770036135333077569914035024449027688735591720976309218211899943791854060868521781476644058793436714356657684954993528199299526129581773171162366358607013866456847825769466756912463275423935428838359854288878964997915610404495147606274 (-746682094699134130141251/194525000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335338085117288287485617379945213614974575881385052446133347060012958871574792635682724886577891839989634982439309521249113415298671543061994214208474905681266941979462823650367810284420320314872778671755341020683722314890165564161684013364863106 (-1494548396437168044213381/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335035940713299002342867930417906242703487126341867728304942003849398848762590309910462453291006200913178811691866512796390738949328313206788023685242437414645616217341358848683083581215735160559695283042017716476838455655636534368154741409886338 (-1494412975808002546536861/389050000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3334831368114252894432557256152879687255771425960341860666567305115965601174476694220352019259455563661514236865620963152399084772063907765280674926688605929138417461488880366339767703809949289663093487691202592942852533460351433203169558644056194 (-747160660904931589857009/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334887264828990560542413219783949812595903461857121008135081849291025232382961206510991064412516177050789636814986325338174669713710646161736964542540801875569630000656326097234693733154796034853354585015090698068140402421118847216355938982330498 (-747173202187024952023749/194525000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3322514191016291879503562883126044547783703112313506629064161836913408170371804503660441123458213920623246387275745074130952524478755388973597761641436029235181504249889365492218080524006666196931975159192336516096449965865142911124040948099592322 (-1488802075727828423328381/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3329550430918068745949539039129459351342501163050443810348514114070201806513693786786978032412619979774833558950380500522484211294408684709955113833512355600035591261725297804602580910737200127514961526948103265871423660077926846044479564697100418 (-745977481778435864961249/194525000000000000000000:ℚ) true)))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (251/80:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤91) (j : Fin n) :
    Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough91_packet0 : ∀ j : Fin 27,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet2 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet2 offset
    rwa [atIndex] at valid
  by_cases h91 : j.val<91
  · let offset : Fin 27 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough91_packet0 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 91 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3334573034648841135150745135967888063124323961138074898069085814768042209076045493602032203954615322939002468922603429875409247135391375916116756406156499320415906474723527010515528814274264491433730224031486342371769694993742812476072797465944320 (-149420557651847357901/38905000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334261200786378564709924091985614609789715366012176921292989994412817023702914423184145825974854344144685175558132752678334624959756826960676809988492403449388078998274316545626820589494814264420863301655184956550048699194803587861789831438737664 (-747032913279236781071619/194525000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335807581055384763064647694952541789342945047224255168207409776134983252323497611501462956331757886810880174370013497460064750130738071434066173608413552903783209541339225200291947171607599821411254961436333999765098420261807307897480257241817344 (-1494758757589971093567399/389050000000000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 91 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3334549123565835928879776417021312829024214763750835457488426206625195767689813677330214351316776516482449906313145559458155249083889558350448004901581776922455776215940293845257372399000040120945452300368525718581419454323022378609825261448798465 (-747097422027206097349509/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334472493493720095173260544016197884631896715228296652449907663022840352835003123396317168135689982873566515667832538982803926160457579295307255042262794303544447452013649130647801804064315354335808288228365106820199798320110260342856093393690881 (-1494160522853756791983381/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335812920676317426947565539772001827427868854083829478064273678001007273062371166524110023747122131483065934775172052520827704061121335054146249537984470673478517528617861593560141028352825425706274109323541421306154970480490541390694983407706369 (-1494761165277061775711619/389050000000000000000000:ℚ) true))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 91 7 1 :=
  .split 0 false packedTree0_packet2 packedTree1_packet2

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree1OK_packet2⟩

private def packedTree3_packet2 : ClippedChartTree 91 7 1 :=
  .leaf (decodeClippedLeaf 16 3324192993884425934962712005000920421621819087250440104968805595972784949046029596224225336204187108525961952247282616694997521429652763182410677277031390239818050952082766635826394991001044025130300624271102378170312389848918304016920478151024898 (-37238858699594959749/9726250000000000000:ℚ) true)

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 91 7 1 :=
  .split 1 true packedTree2_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 91 7 1 :=
  .leaf (decodeClippedLeaf 16 3332695311365770036135333077569914035024449027688735591720976309218211899943791854060868521781476644058793436714356657684954993528199299526129581773171162366358607013866456847825769466756912463275423935428838359854288878964997915610404495147606274 (-746682094699134130141251/194525000000000000000000:ℚ) true)

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 91 7 1 :=
  .split 2 true packedTree4_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 91 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335338085117288287485617379945213614974575881385052446133347060012958871574792635682724886577891839989634982439309521249113415298671543061994214208474905681266941979462823650367810284420320314872778671755341020683722314890165564161684013364863106 (-1494548396437168044213381/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335035940713299002342867930417906242703487126341867728304942003849398848762590309910462453291006200913178811691866512796390738949328313206788023685242437414645616217341358848683083581215735160559695283042017716476838455655636534368154741409886338 (-1494412975808002546536861/389050000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3334831368114252894432557256152879687255771425960341860666567305115965601174476694220352019259455563661514236865620963152399084772063907765280674926688605929138417461488880366339767703809949289663093487691202592942852533460351433203169558644056194 (-747160660904931589857009/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334887264828990560542413219783949812595903461857121008135081849291025232382961206510991064412516177050789636814986325338174669713710646161736964542540801875569630000656326097234693733154796034853354585015090698068140402421118847216355938982330498 (-747173202187024952023749/194525000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 91 7 1 :=
  .leaf (decodeClippedLeaf 16 3322514191016291879503562883126044547783703112313506629064161836913408170371804503660441123458213920623246387275745074130952524478755388973597761641436029235181504249889365492218080524006666196931975159192336516096449965865142911124040948099592322 (-1488802075727828423328381/389050000000000000000000:ℚ) true)

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet2 : ClippedChartTree 91 7 1 :=
  .split 1 true packedTree7_packet2 packedTree8_packet2

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet2,packedTree8OK_packet2⟩

private def packedTree10_packet2 : ClippedChartTree 91 7 1 :=
  .leaf (decodeClippedLeaf 16 3329550430918068745949539039129459351342501163050443810348514114070201806513693786786978032412619979774833558950380500522484211294408684709955113833512355600035591261725297804602580910737200127514961526948103265871423660077926846044479564697100418 (-745977481778435864961249/194525000000000000000000:ℚ) true)

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet2 : ClippedChartTree 91 7 1 :=
  .split 2 true packedTree9_packet2 packedTree10_packet2

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet2,packedTree10OK_packet2⟩

private def packedTree12_packet2 : ClippedChartTree 91 7 1 :=
  .split 0 true packedTree6_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree11OK_packet2⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree12_packet2 from rfl]
  exact packedTree12OK_packet2

private theorem numeric310Signed330BoxG2S6Grouped4Support16 (p : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(251/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (251/80:ℚ) (503/160:ℚ) (503/343:ℚ) supportGrid310SharedP503D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP503D160N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG2S6Grouped4Support16 (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9237751389/3890500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((887355589/778100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(12472278944403/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)=(12472278944403/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(887054976683/625000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)+(((68824027301/400000000000:ℚ):ℚ):ℝ)=(887054976683/625000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (251/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12472278944403/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(251/80:ℚ)) ⟨12472278944403, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(887054976683/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(251/80:ℚ)) ⟨887054976683, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG2S6Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP63D20N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114669882353, 10114669882356), (10229753962435, 10229753962438), (10345250532946, 10345250532949),
  (10461157906628, 10461157906631), (10577474415876, 10577474415879), (10694198412365, 10694198412368), (10811328266684, 10811328266687),
  (10928862367981, 10928862367984), (11046799123615, 11046799123618), (11165136958817, 11165136958820), (11283874316366, 11283874316369),
  (11403009656264, 11403009656267), (11522541455427, 11522541455430), (11642468207377, 11642468207380), (11762788421946, 11762788421949),
  (11883500624990, 11883500624993), (12004603358100, 12004603358103), (12126095178334, 12126095178337), (12247974657941, 12247974657944),
  (12370240384102, 12370240384105), (12492890958675, 12492890958678), (12615924997943, 12615924997946), (12739341132370, 12739341132373),
  (12863138006361, 12863138006364), (12987314278035, 12987314278038), (13111868618990, 13111868618993), (13236799714086, 13236799714089),
  (13362106261225, 13362106261228), (13487786971140, 13487786971143), (13613840567188, 13613840567191), (13740265785145, 13740265785148),
  (13867061373011, 13867061373014), (13994226090812, 13994226090815), (14121758710415, 14121758710418), (14249658015338, 14249658015341),
  (14377922800571, 14377922800574), (14506551872399, 14506551872402), (14635544048226, 14635544048229), (14764898156407, 14764898156410),
  (14894613036080, 14894613036083), (15024687537005, 15024687537008), (15155120519401, 15155120519404), (15285910853794, 15285910853797),
  (15417057420863, 15417057420866), (15548559111286, 15548559111289), (15680414825598, 15680414825601), (15812623474048, 15812623474051),
  (15945183976452, 15945183976455), (16078095262061, 16078095262064), (16211356269424, 16211356269427), (16344965946253, 16344965946256),
  (16478923249297, 16478923249300), (16613227144211, 16613227144214), (16747876605434, 16747876605437), (16882870616065, 16882870616068),
  (17018208167742, 17018208167745), (17153888260526, 17153888260529), (17289909902786, 17289909902789), (17426272111081, 17426272111084),
  (17562973910056, 17562973910059), (17700014332326, 17700014332329), (17837392418375, 17837392418378), (17975107216445, 17975107216448),
  (18113157782437, 18113157782440), (18251543179809, 18251543179812), (18390262479476, 18390262479479), (18529314759713, 18529314759716),
  (18668699106056, 18668699106059), (18808414611216, 18808414611219), (18948460374977, 18948460374980), (19088835504111, 19088835504114),
  (19229539112288, 19229539112291), (19370570319988, 19370570319991), (19511928254415, 19511928254418), (19653612049413, 19653612049416),
  (19795620845381, 19795620845384), (19937953789196, 19937953789199), (20080610034126, 20080610034129), (20223588739760, 20223588739763),
  (20366889071920, 20366889071923), (20510510202595, 20510510202598), (20654451309860, 20654451309863), (20798711577804, 20798711577807),
  (20943290196458, 20943290196461), (21088186361725, 21088186361728), (21233399275306, 21233399275309), (21378928144637, 21378928144640),
  (21524772182815, 21524772182818), (21670930608539, 21670930608542), (21817402646036, 21817402646039), (21964187525004, 21964187525007),
  (22111284480544, 22111284480547), (22258692753099, 22258692753102), (22406411588394, 22406411588397), (22554440237374, 22554440237377),
  (22702777956146, 22702777956149), (22851424005916, 22851424005919), (23000377652941, 23000377652944), (23149638168461, 23149638168464),
  (23299204828651, 23299204828654), (23449076914565, 23449076914568), (23599253712079, 23599253712082), (23749734511838, 23749734511841),
  (23900518609210, 23900518609213), (24051605304224, 24051605304227), (24202993901529, 24202993901532), (24354683710336, 24354683710339),
  (24506674044376, 24506674044379), (24658964221845, 24658964221848), (24811553565359, 24811553565362), (24964441401909, 24964441401912),
  (25117627062811, 25117627062814), (25271109883662, 25271109883665), (25424889204293, 25424889204296), (25578964368728, 25578964368731),
  (25733334725138, 25733334725141), (25887999625799, 25887999625802), (26042958427047, 26042958427050), (26198210489239, 26198210489242),
  (26353755176711, 26353755176714), (26509591857735, 26509591857738), (26665719904484, 26665719904487), (26822138692986, 26822138692989),
  (26978847603089, 26978847603092), (27135846018424, 27135846018427), (27293133326361, 27293133326364), (27450708917979, 27450708917982),
  (27608572188023, 27608572188026)
]

private def supportGrid310SharedP63D20N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP63D20N128[i.val]!⟩

private theorem supportGridValid310SharedP63D20N128 : supportGrid310SharedP63D20N128.Valid (63/43:ℚ) (63/43:ℚ) := by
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

private def supportWords_packet3 : Array ℕ := #[861669967109798227812481639562089957928114917566391573057154452813871242706510354756215366546521279172311639013611569438244934880633163382626447470712562550466528332456448430838413171674229420836037408311408584358342101737979398824963526106658643889076387652189411606532543905188605745603880522491164961257949811582485846269839775250378467535652514550304471541079088921456116716435131362268293693004256243925226580,
  971002551505531501865704166138282904230009860849052957976561057614717214415247011223684543280125391089158974763186887109090194215956061131539359815539892390549572379315907770430344052733888917319724930378203985506307347503428171235751642977514226134042264672948736273957087316608580798168150376017844521221615238672519381681571466243670839814999101478021888166081406809133145782935044498474203635278429335860320017,
  927420946670939475611080357817998868834165769972634194694285453971165500820849090771954613189428719795258144775413749639339307314034378334137147881233927734733598449315286213890090089170394476600412012960577940832352082878146360886674641240331041093835238235219181867540018214231735840750090034093486479434047594409790865522253880445904014487052676352894647398745821955449363079976174453767671076576442155180455413,
  984690366879613130019692232211668092910314323413446923822057960349100937939944395920180840765786499036229070174385414373952059959401924911169669868476205248227995108469440077307551897473154549190137959667830864632413251514054880307276814842302428499437036883439393715597820138890828774182687775660661212464384178789013548608320380945690792108985896364220350831841444151782009712044892390673240490761155286787278015,
  978812049230833053157103348862079668905344193748657458715081531352988574897435506138784223929655964663644303647689468795135208230349094781704746315923822348328182687144460357398576740678288452184356947114588132421604809599980933816406437271631949378655940193172570024138875586126222014609269172208556025183045178042688643950045621218689727057903923475331670265577571651116245557154426430110247203010935168144165794,
  19338903902252035210302859440338959741251230602440523601018344441138810601371616299780423641662226925444]

private def model_packet3 : ClippedChartReplay 128 84 7 1 where
  core := ⟨⟨(1781507017/1559300000:ℚ),(18467844417/7796500000:ℚ),(877/1250:ℚ),(2466802178389/10000000000000:ℚ),(171620074319/1000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords_packet3[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11513/3125000:ℚ),(11513/3125000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1246083146867/1250000000000:ℚ),(1437601/50000000:ℚ),(368053/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1621809/100000000:ℚ),(11513/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246083146867/1250000000000:ℚ),(1620219/100000000:ℚ),(1437601/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1621809/100000000:ℚ),(1621809/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246083146867/1250000000000:ℚ),(368053/100000000:ℚ),(1437601/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4968698118583/5000000000000:ℚ),(574477/20000000:ℚ),(574477/20000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 84 7 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3345938639202753382549868634288978172091992985536573451663749191443014844731876571399069551518067553275916088403860330939438610666399450396671232060623649953608220953974963776244023796460530225737774974719789180327481323094628745512600509705101568 (-15022851350181187209521871/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345456562596801045734220370538173976100769952701478873322405815030856701750873216656100244476674985085201037044632295040848153107824217328509729720422084854821399013574400040882393347051266731839910706550050416303820195606240611272737230374576384 (-15020686564175020667298957/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346953375555394673161153662249911904677492949557054740559594506065125134956627235095939440189274250017974372823369016151216137894915590192991172782321129463580403906477184066077106040971624974934410520073232030450184294358104946668597723764891904 (-7513703375301074498757333/1949125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3345492325033583816207048344614544328569620708896490542193773816081847314358033971391258108068453606087514273320016869920096654488852921411934124511086110912494838739367350493636445959704042450196625367621929484636067790251326477573957014088589569 (-234700738247570262198957/60910156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345758993517036217635430055727291487763080777225000867983892435048461199782554323836141649447421471567253835778089711481195740877189201423292971538395311941327115265816904719372069483248304489038285795758333281917573688059954975725364502296535297 (-938877759284447636192703/243640625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346849891097027790941314436044636417489839962265398384534717687749243936133682892728067241337760623945154909050121153090818357967450151091813201577700956624643922400313167944901385840603150690157304758628524224616619289184462032843824433103380737 (-601077694766324792049/155930000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3339699930292853035774375374933406753560143517557569962433849825362246359439574102078416338202916096050395521208075640184001528616145376075634118469588344253477107151597106825032431712714453599618729116353199851478353947590461675437053290331164802 (-14994840116847513868359291/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3339612568885009691679792043280258251845587588965618009631348904601895627554892441385544056871738094176659361816034048454649632846752664285412112587310911517577463032660452954320562467711495745402113348190191935907836102341175985746323601763635330 (-14994447631286644162809291/3898250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346275842776378442845477828514737203145526663141560541003306320379009551132838118989510135430515607761052531817231978765215652723516671422363891040413775015116465132591189123584456440223905049981196545480881615667780196293050183869673690045304962 (-3004873051345036565766441/779650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345986044617862003904258068102141401480366996139344107544570204099993511553681358544042651678527378162309553482833622194524695567718667155154378189003966071388748112831154155414598078428793217434219586357080991395388831239408247851500680317776002 (-15023063769080439540967539/3898250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3345817859581951395917721294173929994497486814277794517446475448691195469127820399615792101109971075425150330604222294994992977622954200922024106787014202709260091012058977984606331795948539524336917371701229097941820816903535282036989335250247810 (-1877788613909940118626063/487281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345864327307530592399581934378486092659683295563007385550711823132954168644991957784405724279470666672242884479610509319322013091108252135403452859695880928703114281163569620598333814009811043567976872137999103234388633553928441440847225274753154 (-15022517146241171216223429/3898250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3336036559629133171486341956779775384761158311057154769911465787780644818353335019677132966799611170621853056052199618741150914745615717173738519821703844330930350666089784367116405091696862186183751318344168162621610828355730280167028139500585090 (-14978391801577798838390709/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3338122710457094800083352892250472262746674225810799266329061504019404274884145195753028283965480857891471454889859948831183866508709797000999205638220920231586177717905201876272490442407602927475852585087362023397335649597160901354133356431548675 (-117091863323482462480209/30455078125000000000000:ℚ) true)))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (503/160:ℚ) := by
  decide +kernel

private def supportIndex_packet3 {n : ℕ} (start : ℕ) (bound : start+n≤84) (j : Fin n) :
    Fin 84 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet3 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex_packet3 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough84_packet1 : ∀ j : Fin 20,((model_packet3.core.support (supportIndex_packet3 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet3 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet3 offset
    rwa [atIndex] at valid
  by_cases h84 : j.val<84
  · let offset : Fin 20 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet3 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough84_packet1 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet3 : ClippedChartTree 84 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3345938639202753382549868634288978172091992985536573451663749191443014844731876571399069551518067553275916088403860330939438610666399450396671232060623649953608220953974963776244023796460530225737774974719789180327481323094628745512600509705101568 (-15022851350181187209521871/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345456562596801045734220370538173976100769952701478873322405815030856701750873216656100244476674985085201037044632295040848153107824217328509729720422084854821399013574400040882393347051266731839910706550050416303820195606240611272737230374576384 (-15020686564175020667298957/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346953375555394673161153662249911904677492949557054740559594506065125134956627235095939440189274250017974372823369016151216137894915590192991172782321129463580403906477184066077106040971624974934410520073232030450184294358104946668597723764891904 (-7513703375301074498757333/1949125000000000000000000:ℚ) true))

private theorem packedTree0OK_packet3 : packedTree0_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet3 : ClippedChartTree 84 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3345492325033583816207048344614544328569620708896490542193773816081847314358033971391258108068453606087514273320016869920096654488852921411934124511086110912494838739367350493636445959704042450196625367621929484636067790251326477573957014088589569 (-234700738247570262198957/60910156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345758993517036217635430055727291487763080777225000867983892435048461199782554323836141649447421471567253835778089711481195740877189201423292971538395311941327115265816904719372069483248304489038285795758333281917573688059954975725364502296535297 (-938877759284447636192703/243640625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346849891097027790941314436044636417489839962265398384534717687749243936133682892728067241337760623945154909050121153090818357967450151091813201577700956624643922400313167944901385840603150690157304758628524224616619289184462032843824433103380737 (-601077694766324792049/155930000000000000000:ℚ) true))

private theorem packedTree1OK_packet3 : packedTree1_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet3 : ClippedChartTree 84 7 1 :=
  .split 0 false packedTree0_packet3 packedTree1_packet3

private theorem packedTree2OK_packet3 : packedTree2_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet3,packedTree1OK_packet3⟩

private def packedTree3_packet3 : ClippedChartTree 84 7 1 :=
  .leaf (decodeClippedLeaf 16 3339699930292853035774375374933406753560143517557569962433849825362246359439574102078416338202916096050395521208075640184001528616145376075634118469588344253477107151597106825032431712714453599618729116353199851478353947590461675437053290331164802 (-14994840116847513868359291/3898250000000000000000000:ℚ) true)

private theorem packedTree3OK_packet3 : packedTree3_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet3 : ClippedChartTree 84 7 1 :=
  .split 1 true packedTree2_packet3 packedTree3_packet3

private theorem packedTree4OK_packet3 : packedTree4_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet3,packedTree3OK_packet3⟩

private def packedTree5_packet3 : ClippedChartTree 84 7 1 :=
  .leaf (decodeClippedLeaf 16 3339612568885009691679792043280258251845587588965618009631348904601895627554892441385544056871738094176659361816034048454649632846752664285412112587310911517577463032660452954320562467711495745402113348190191935907836102341175985746323601763635330 (-14994447631286644162809291/3898250000000000000000000:ℚ) true)

private theorem packedTree5OK_packet3 : packedTree5_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet3 : ClippedChartTree 84 7 1 :=
  .split 2 true packedTree4_packet3 packedTree5_packet3

private theorem packedTree6OK_packet3 : packedTree6_packet3.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet3,packedTree5OK_packet3⟩

private def packedTree7_packet3 : ClippedChartTree 84 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346275842776378442845477828514737203145526663141560541003306320379009551132838118989510135430515607761052531817231978765215652723516671422363891040413775015116465132591189123584456440223905049981196545480881615667780196293050183869673690045304962 (-3004873051345036565766441/779650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345986044617862003904258068102141401480366996139344107544570204099993511553681358544042651678527378162309553482833622194524695567718667155154378189003966071388748112831154155414598078428793217434219586357080991395388831239408247851500680317776002 (-15023063769080439540967539/3898250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3345817859581951395917721294173929994497486814277794517446475448691195469127820399615792101109971075425150330604222294994992977622954200922024106787014202709260091012058977984606331795948539524336917371701229097941820816903535282036989335250247810 (-1877788613909940118626063/487281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345864327307530592399581934378486092659683295563007385550711823132954168644991957784405724279470666672242884479610509319322013091108252135403452859695880928703114281163569620598333814009811043567976872137999103234388633553928441440847225274753154 (-15022517146241171216223429/3898250000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet3 : packedTree7_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet3 : ClippedChartTree 84 7 1 :=
  .leaf (decodeClippedLeaf 16 3336036559629133171486341956779775384761158311057154769911465787780644818353335019677132966799611170621853056052199618741150914745615717173738519821703844330930350666089784367116405091696862186183751318344168162621610828355730280167028139500585090 (-14978391801577798838390709/3898250000000000000000000:ℚ) true)

private theorem packedTree8OK_packet3 : packedTree8_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet3 : ClippedChartTree 84 7 1 :=
  .split 1 true packedTree7_packet3 packedTree8_packet3

private theorem packedTree9OK_packet3 : packedTree9_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet3,packedTree8OK_packet3⟩

private def packedTree10_packet3 : ClippedChartTree 84 7 1 :=
  .leaf (decodeClippedLeaf 16 3338122710457094800083352892250472262746674225810799266329061504019404274884145195753028283965480857891471454889859948831183866508709797000999205638220920231586177717905201876272490442407602927475852585087362023397335649597160901354133356431548675 (-117091863323482462480209/30455078125000000000000:ℚ) true)

private theorem packedTree10OK_packet3 : packedTree10_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet3 : ClippedChartTree 84 7 1 :=
  .split 2 true packedTree9_packet3 packedTree10_packet3

private theorem packedTree11OK_packet3 : packedTree11_packet3.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet3,packedTree10OK_packet3⟩

private def packedTree12_packet3 : ClippedChartTree 84 7 1 :=
  .split 0 true packedTree6_packet3 packedTree11_packet3

private theorem packedTree12OK_packet3 : packedTree12_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet3,packedTree11OK_packet3⟩

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet3=packedTree12_packet3 from rfl]
  exact packedTree12OK_packet3

private theorem numeric310Signed330BoxG2S7Grouped4Support16 (p : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(503/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (503/160:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Signed330BoxG2S7Grouped4Support16 (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet3.core.signs i (model_packet3.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18467844417/7796500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((1781507017/1559300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(12466802178389/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)=(12466802178389/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(14183002921579/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)+(((171620074319/1000000000000:ℚ):ℚ):ℝ)=(14183002921579/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (503/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12466802178389/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(503/160:ℚ)) ⟨12466802178389, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14183002921579/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(503/160:ℚ)) ⟨14183002921579, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG2S7Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP101D32N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229540140587, 10229540140590), (10460723932239, 10460723932242), (10693537972675, 10693537972678),
  (10927969168018, 10927969168021), (11164004721251, 11164004721254), (11401632121263, 11401632121266), (11640839132456, 11640839132459),
  (11881613784874, 11881613784877), (12123944364804, 12123944364807), (12367819405856, 12367819405859), (12613227680446, 12613227680449),
  (12860158191706, 12860158191709), (13108600165752, 13108600165755), (13358543044319, 13358543044322), (13609976477729, 13609976477732),
  (13862890318173, 13862890318176), (14117274613292, 14117274613295), (14373119600038, 14373119600041), (14630415698803, 14630415698806),
  (14889153507798, 14889153507801), (15149323797664, 15149323797667), (15410917506318, 15410917506321), (15673925734004, 15673925734007),
  (15938339738547, 15938339738550), (16204150930797, 16204150930800), (16471350870262, 16471350870265), (16739931260904, 16739931260907),
  (17009883947100, 17009883947103), (17281200909768, 17281200909771), (17553874262624, 17553874262627), (17827896248601, 17827896248604),
  (18103259236379, 18103259236382), (18379955717066, 18379955717069), (18657978300977, 18657978300980), (18937319714554, 18937319714557),
  (19217972797373, 19217972797376), (19499930499274, 19499930499277), (19783185877583, 19783185877586), (20067732094434, 20067732094437),
  (20353562414183, 20353562414186), (20640670200908, 20640670200911), (20929048915994, 20929048915997), (21218692115803, 21218692115806),
  (21509593449414, 21509593449417), (21801746656442, 21801746656445), (22095145564928, 22095145564931), (22389784089296, 22389784089299),
  (22685656228370, 22685656228373), (22982756063467, 22982756063470), (23281077756534, 23281077756537), (23580615548354, 23580615548357),
  (23881363756805, 23881363756808), (24183316775167, 24183316775170), (24486469070488, 24486469070491), (24790815181993, 24790815181996),
  (25096349719542, 25096349719545), (25403067362137, 25403067362140), (25710962856467, 25710962856470), (26020031015501, 26020031015504),
  (26330266717115, 26330266717118), (26641664902766, 26641664902769), (26954220576195, 26954220576198), (27267928802175, 27267928802178),
  (27582784705288, 27582784705291)
]

private def supportGrid310SharedP101D32N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP101D32N64[i.val]!⟩

private theorem supportGridValid310SharedP101D32N64 : supportGrid310SharedP101D32N64.Valid (101/69:ℚ) (101/69:ℚ) := by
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

private def supportWords_packet4 : Array ℕ := #[866547503342970193957199854474253308054213352330368905287965627417997514396806900991358908884483130056279160267863292359799822777691044229450536153884649209332073890218799830918080024269622686440752761999896304170875713907183615424099359732408484519646672364378985430535415836092506729993609215352984202667728465447830761582825376080098391779507768663505085409005255615736320907963500007589672553100821783714358732,
  865274006626664651870668951380112030810570691725686418476409294335065059093935640229416341965138796210230284419674705898698162533031370100438608992365292327358137308746485461107361921350179640114989179364004821583040571963193575505732758801800092240211639244119192702268073285743349445799591975515701379314267515768443518375036085105795788204970686968323030343748663904887779762533711721177343160387389583977173976,
  846483302034225076042422311087649456912644508848362914753387095365379248718043631618513311196538496428059604182930298136139850970508586735219432759348132320876991240163977136446012499475183768186740688600771815037205452111233000527231805596704656642686116642256734684915482439156953226527167069980863551364097119170585225836322711080805263701960502631843472862499928838310984029114375578858794672556745873542161685,
  924792861691608309919908361931274909979149355280131857803292802624331393320055741221748218102316284270271127946546080468755088574451366426172704538480286401269308705365300675924441987272148772442035728735020245625490652439400808469391224437506543307725197515120456595586018037257760668872909184219432079181591595406412079011167242498466108668449362661893125777774783595282151355588811165901391014901729624831065304,
  924828151458772844692069298305122608517560493088524148013614546039938217053637486133342571149702009391270105661295015769835591255948763555935238787775882697446722562255854617901537839573729431301832329609273919366015806991309465965415370282708140853685704450977354545754324969182212280051593345301610993952693351863285856930560726224184817581631526519995141872737972472840409336452393657901613677617990335144109264,
  1657951633307128274449573840030303562511414498396804611096588219571417623470919631730127310019146764690953555340130386845609637784]

private def model_packet4 : ClippedChartReplay 64 85 7 1 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP101D32N64 (by decide) (101/69:ℚ) supportWords_packet4[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(362939/100000000:ℚ),(362939/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(1423211/50000000:ℚ),(181293/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(1604681/100000000:ℚ),(362939/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(1603127/100000000:ℚ),(1423211/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1604681/100000000:ℚ),(1604681/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(181293/50000000:ℚ),(1423211/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9937977397381/10000000000000:ℚ),(2843667/100000000:ℚ),(2843667/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet4 : ClippedChartTree 85 7 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356411380995944788518237253323085314339636324608658121795824009693880874075606646024935800724977505638827853495944449499667404359098024134167252903558422097654001746490283982032415922899597851851270618649883761152898831323875926552893863097614592 (-52429973352338489645277/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356178287007038951048068055672853864640353591173926197506195084666089795098969394079645275713871744996391640928866213790140312229061286804388162689446058248207214529683458121498391746484480302877115592699626790218557824335200408448115802674381056 (-104852665849169139830637/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357706330236354465364792441672156317218029901061270351551231657281690487827799698631722908448835428807763605538825110570952847143353545754395674731593475587746431010983580870142585539400968298144714692360563870805219425638830107853683656638152960 (-104900402328758701808691/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356458031050042931416086597693296460245718442003745351010866860184302189155017530968842804512123543858809530539798033126095771743401754175431446549443283388971425513054880494417224174858483036552413525920371541561447523585432713138401531400634625 (-104861405217673435877583/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356441256826235114786580527060622893142717106475295510751324601468441071838565378078802216981942708085908127301375785841678237281774052485595085598558140820375661482435550312349452976281691853134720912627906818186697678788699862767636457038627073 (-8388870378735053577/2170000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357674839496317919248888746901395241811904034121484267862206477944432831071725971063372294114276027203365639226693357102370157419332228052787127541318913137411897439784032479193924806865562726379056302747367500034266940206724742266613730348712193 (-5244970958715738101661/1356250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3348247387106275785774029696329256749960427770851433754663192589179629605285506691100656466453706178500896229898522255640258615960358319235501338451521535092594450679399966044053899297320926007860429960995362015226007337395012372247042768960307458 (-104604890005340334683691/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354615757640577364860448609812944210281540221741740490090362369433301969317196506903382250854060808440330040336717936780961691539988947800135896031884227541494361591083140416441514306081081533276654859620041795880800008795190083695827997048520962 (-10480384944203479931769/2712500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357213131590704415429025547067002297855281113416589008724163872939420668357380928338949099974094755085942514998375431189720260224532695787111828549159799878223006957701664430303228816647757156584818723694122302533202151971401954197008074888851586 (-104884994637429870752583/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356974229136100790631838910762955799726956986032214054803364529080872284686767140164132256725027289714145460648819536696935693623474995981257046059059118498010012573575165784403227254045946318196975025424340912017407113485431317784264331589636226 (-52438765579779510954723/13562500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3356774266843908977544282944359083290261695278058334182257221138136774119559367000522474836312668801963999356672582644985676666983221617753019440338044170244386495514047120111287303012067559268110396793193254497816668670949945157012116541781844098 (-167794054502732391/43400000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356830215652509772946218610629347514471218603223122621849546500186672734996923659190948176218796389727051489824829616541639987296818764214495374144678386224077942750374911949737178133079703594872542023888912523313476878104460776079043871554535554 (-104873030085337258876959/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3345504697325988545049712998739351506489154534091030236620408882444917705224395880449612692482054706757869181349475343352395374222242810571377343246346607830914140698858595481957849516864641966474787150387841204354827184029510763541862267415335042 (-104519204336599054805637/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354973069445226767039045074028741135866314647855380235196685764982772574529816993718796291230237657343451076845836589451191560675387227214899973904788788250209305488180538220925499595148050421568945720796849550874441848315061498801932214317957379 (-104815013584498296687939/27125000000000000000000:ℚ) true)))

private theorem cap_checked_packet4 : ∀ j,ClippedCapPowers.Valid (model_packet4.capPower j) (model_packet4.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex_packet4 {n : ℕ} (start : ℕ) (bound : start+n≤85) (j : Fin n) :
    Fin 85 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet4 : ∀ j : Fin 64,((model_packet4.core.support (supportIndex_packet4 0 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem supportThrough85 : ∀ j : Fin 21,((model_packet4.core.support (supportIndex_packet4 64 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem support_checked_packet4 : ∀ j,((model_packet4.core.support j).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet4 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet4 offset
    rwa [atIndex] at valid
  by_cases h85 : j.val<85
  · let offset : Fin 21 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet4 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough85 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet4 : ClippedChartTree 85 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356411380995944788518237253323085314339636324608658121795824009693880874075606646024935800724977505638827853495944449499667404359098024134167252903558422097654001746490283982032415922899597851851270618649883761152898831323875926552893863097614592 (-52429973352338489645277/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356178287007038951048068055672853864640353591173926197506195084666089795098969394079645275713871744996391640928866213790140312229061286804388162689446058248207214529683458121498391746484480302877115592699626790218557824335200408448115802674381056 (-104852665849169139830637/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357706330236354465364792441672156317218029901061270351551231657281690487827799698631722908448835428807763605538825110570952847143353545754395674731593475587746431010983580870142585539400968298144714692360563870805219425638830107853683656638152960 (-104900402328758701808691/27125000000000000000000:ℚ) true))

private theorem packedTree0OK_packet4 : packedTree0_packet4.check model_packet4 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet4 : ClippedChartTree 85 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356458031050042931416086597693296460245718442003745351010866860184302189155017530968842804512123543858809530539798033126095771743401754175431446549443283388971425513054880494417224174858483036552413525920371541561447523585432713138401531400634625 (-104861405217673435877583/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356441256826235114786580527060622893142717106475295510751324601468441071838565378078802216981942708085908127301375785841678237281774052485595085598558140820375661482435550312349452976281691853134720912627906818186697678788699862767636457038627073 (-8388870378735053577/2170000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357674839496317919248888746901395241811904034121484267862206477944432831071725971063372294114276027203365639226693357102370157419332228052787127541318913137411897439784032479193924806865562726379056302747367500034266940206724742266613730348712193 (-5244970958715738101661/1356250000000000000000:ℚ) true))

private theorem packedTree1OK_packet4 : packedTree1_packet4.check model_packet4 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet4 : ClippedChartTree 85 7 1 :=
  .split 0 false packedTree0_packet4 packedTree1_packet4

private theorem packedTree2OK_packet4 : packedTree2_packet4.check model_packet4 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet4,packedTree1OK_packet4⟩

private def packedTree3_packet4 : ClippedChartTree 85 7 1 :=
  .leaf (decodeClippedLeaf 16 3348247387106275785774029696329256749960427770851433754663192589179629605285506691100656466453706178500896229898522255640258615960358319235501338451521535092594450679399966044053899297320926007860429960995362015226007337395012372247042768960307458 (-104604890005340334683691/27125000000000000000000:ℚ) true)

private theorem packedTree3OK_packet4 : packedTree3_packet4.check model_packet4 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet4 : ClippedChartTree 85 7 1 :=
  .split 1 true packedTree2_packet4 packedTree3_packet4

private theorem packedTree4OK_packet4 : packedTree4_packet4.check model_packet4 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet4,packedTree3OK_packet4⟩

private def packedTree5_packet4 : ClippedChartTree 85 7 1 :=
  .leaf (decodeClippedLeaf 16 3354615757640577364860448609812944210281540221741740490090362369433301969317196506903382250854060808440330040336717936780961691539988947800135896031884227541494361591083140416441514306081081533276654859620041795880800008795190083695827997048520962 (-10480384944203479931769/2712500000000000000000:ℚ) true)

private theorem packedTree5OK_packet4 : packedTree5_packet4.check model_packet4 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet4 : ClippedChartTree 85 7 1 :=
  .split 2 true packedTree4_packet4 packedTree5_packet4

private theorem packedTree6OK_packet4 : packedTree6_packet4.check model_packet4 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet4,packedTree5OK_packet4⟩

private def packedTree7_packet4 : ClippedChartTree 85 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357213131590704415429025547067002297855281113416589008724163872939420668357380928338949099974094755085942514998375431189720260224532695787111828549159799878223006957701664430303228816647757156584818723694122302533202151971401954197008074888851586 (-104884994637429870752583/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356974229136100790631838910762955799726956986032214054803364529080872284686767140164132256725027289714145460648819536696935693623474995981257046059059118498010012573575165784403227254045946318196975025424340912017407113485431317784264331589636226 (-52438765579779510954723/13562500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3356774266843908977544282944359083290261695278058334182257221138136774119559367000522474836312668801963999356672582644985676666983221617753019440338044170244386495514047120111287303012067559268110396793193254497816668670949945157012116541781844098 (-167794054502732391/43400000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356830215652509772946218610629347514471218603223122621849546500186672734996923659190948176218796389727051489824829616541639987296818764214495374144678386224077942750374911949737178133079703594872542023888912523313476878104460776079043871554535554 (-104873030085337258876959/27125000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet4 : packedTree7_packet4.check model_packet4 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet4 : ClippedChartTree 85 7 1 :=
  .leaf (decodeClippedLeaf 16 3345504697325988545049712998739351506489154534091030236620408882444917705224395880449612692482054706757869181349475343352395374222242810571377343246346607830914140698858595481957849516864641966474787150387841204354827184029510763541862267415335042 (-104519204336599054805637/27125000000000000000000:ℚ) true)

private theorem packedTree8OK_packet4 : packedTree8_packet4.check model_packet4 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet4 : ClippedChartTree 85 7 1 :=
  .split 1 true packedTree7_packet4 packedTree8_packet4

private theorem packedTree9OK_packet4 : packedTree9_packet4.check model_packet4 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet4,packedTree8OK_packet4⟩

private def packedTree10_packet4 : ClippedChartTree 85 7 1 :=
  .leaf (decodeClippedLeaf 16 3354973069445226767039045074028741135866314647855380235196685764982772574529816993718796291230237657343451076845836589451191560675387227214899973904788788250209305488180538220925499595148050421568945720796849550874441848315061498801932214317957379 (-104815013584498296687939/27125000000000000000000:ℚ) true)

private theorem packedTree10OK_packet4 : packedTree10_packet4.check model_packet4 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet4 : ClippedChartTree 85 7 1 :=
  .split 2 true packedTree9_packet4 packedTree10_packet4

private theorem packedTree11OK_packet4 : packedTree11_packet4.check model_packet4 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet4,packedTree10OK_packet4⟩

private def packedTree12_packet4 : ClippedChartTree 85 7 1 :=
  .split 0 true packedTree6_packet4 packedTree11_packet4

private theorem packedTree12OK_packet4 : packedTree12_packet4.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet4,packedTree11OK_packet4⟩

private theorem tree_checked_packet4 : tree_packet4.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet4=packedTree12_packet4 from rfl]
  exact packedTree12OK_packet4

private theorem numeric310Signed330BoxG2S8Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet4.core.parameters p X model_packet4.core.orders model_packet4.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (bank : ∀ j,(model_packet4.bank j).eval (chartPoint p X)≤(model_packet4.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet4.core.orders model_packet4.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet4.core p (63/20:ℚ) (101/32:ℚ) (101/69:ℚ) supportGrid310SharedP101D32N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP101D32N64,support_checked_packet4,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet4,asRow,Row.eval]
    simp
  exact tree_packet4.sound ⟨hCore,cap_checked_packet4,bank⟩ ranges tree_checked_packet4




private theorem physical310Signed330BoxG2S8Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet4.core.parameters.k:ℝ) (model_packet4.core.parameters.A:ℝ)
      (model_packet4.core.parameters.d:ℝ) X model_packet4.core.orders model_packet4.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet4.core.signs i (model_packet4.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet4.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet4.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet4.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)+(model_packet4.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG2S8Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP253D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114458259936, 10114458259939), (10229327559133, 10229327559136), (10344606194813, 10344606194816),
  (10460292484219, 10460292484222), (10576384764231, 10576384764234), (10692881390989, 10692881390992), (10809780739530, 10809780739533),
  (10927081203429, 10927081203432), (11044781194456, 11044781194459), (11162879142236, 11162879142239), (11281373493919, 11281373493922),
  (11400262713863, 11400262713866), (11519545283320, 11519545283323), (11639219700130, 11639219700133), (11759284478427, 11759284478430),
  (11879738148344, 11879738148347), (12000579255740, 12000579255743), (12121806361913, 12121806361916), (12243418043341, 12243418043344),
  (12365412891412, 12365412891415), (12487789512175, 12487789512178), (12610546526083, 12610546526086), (12733682567754, 12733682567757),
  (12857196285730, 12857196285733), (12981086342245, 12981086342248), (13105351412999, 13105351413002), (13229990186931, 13229990186934),
  (13355001366009, 13355001366012), (13480383665011, 13480383665014), (13606135811323, 13606135811326), (13732256544731, 13732256544734),
  (13858744617229, 13858744617232), (13985598792819, 13985598792822), (14112817847325, 14112817847328), (14240400568207, 14240400568210),
  (14368345754380, 14368345754383), (14496652216033, 14496652216036), (14625318774463, 14625318774466), (14754344261894, 14754344261897),
  (14883727521323, 14883727521326), (15013467406346, 15013467406349), (15143562781007, 15143562781010), (15274012519636, 15274012519639),
  (15404815506700, 15404815506703), (15535970636652, 15535970636655), (15667476813782, 15667476813785), (15799332952077, 15799332952080),
  (15931537975079, 15931537975082), (16064090815746, 16064090815749), (16196990416318, 16196990416321), (16330235728182, 16330235728185),
  (16463825711748, 16463825711751), (16597759336314, 16597759336317), (16732035579948, 16732035579951), (16866653429360, 16866653429363),
  (17001611879787, 17001611879790), (17136909934870, 17136909934873), (17272546606545, 17272546606548), (17408520914923, 17408520914926),
  (17544831888184, 17544831888187), (17681478562465, 17681478562468), (17818459981754, 17818459981757), (17955775197787, 17955775197790),
  (18093423269939, 18093423269942), (18231403265132, 18231403265135), (18369714257726, 18369714257729), (18508355329428, 18508355329431),
  (18647325569196, 18647325569199), (18786624073141, 18786624073144), (18926249944437, 18926249944440), (19066202293233, 19066202293236),
  (19206480236560, 19206480236563), (19347082898245, 19347082898248), (19488009408825, 19488009408828), (19629258905463, 19629258905466),
  (19770830531867, 19770830531870), (19912723438202, 19912723438205), (20054936781019, 20054936781022), (20197469723167, 20197469723170),
  (20340321433725, 20340321433728), (20483491087918, 20483491087921), (20626977867046, 20626977867049), (20770780958411, 20770780958414),
  (20914899555243, 20914899555246), (21059332856630, 21059332856633), (21204080067448, 21204080067451), (21349140398292, 21349140398295),
  (21494513065407, 21494513065410), (21640197290626, 21640197290629), (21786192301301, 21786192301304), (21932497330237, 21932497330240),
  (22079111615633, 22079111615636), (22226034401019, 22226034401022), (22373264935192, 22373264935195), (22520802472157, 22520802472160),
  (22668646271068, 22668646271071), (22816795596172, 22816795596175), (22965249716745, 22965249716748), (23114007907044, 23114007907047),
  (23263069446244, 23263069446247), (23412433618386, 23412433618389), (23562099712324, 23562099712327), (23712067021671, 23712067021674),
  (23862334844747, 23862334844750), (24012902484525, 24012902484528), (24163769248585, 24163769248588), (24314934449058, 24314934449061),
  (24466397402584, 24466397402587), (24618157430257, 24618157430260), (24770213857581, 24770213857584), (24922566014420, 24922566014423),
  (25075213234955, 25075213234958), (25228154857637, 25228154857640), (25381390225142, 25381390225145), (25534918684324, 25534918684327),
  (25688739586176, 25688739586179), (25842852285785, 25842852285788), (25997256142286, 25997256142289), (26151950518828, 26151950518831),
  (26306934782524, 26306934782527), (26462208304417, 26462208304420), (26617770459437, 26617770459440), (26773620626362, 26773620626365),
  (26929758187777, 26929758187780), (27086182530041, 27086182530044), (27242893043243, 27242893043246), (27399889121169, 27399889121172),
  (27557170161263, 27557170161266)
]

private def supportGrid310SharedP253D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP253D80N128[i.val]!⟩

private theorem supportGridValid310SharedP253D80N128 : supportGrid310SharedP253D80N128.Valid (253/173:ℚ) (253/173:ℚ) := by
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

private def supportWords_packet5 : Array ℕ := #[981185370923784821859402633037463893925422826461341103746002988679745711261610671106887236605751686238251002554908803163477298974611985575848848120276997993797411810844560975598623893897903782941156143022097471128367952717419769083386707932137227537703083899753323436772916647017795967406019886167289259269306337046492727461282513888984410822835448376667260942589109188219321852707150829211001607931706347375938488,
  971964903764793612783316584004928383081436406738749622876913377553266650570428712753353848557690175560622331752832274896988758274690113803810420320594904821892341998652175842042374530504097691694813127425587375288879417326586615612407446983400223955141564771737210521098658688655225149335418769072843690113369223820497756322478544812214709550364615417264725555805632209480851866458633544526809372361822484997340275,
  862454838446219117218516426260581881071467666090483015022272878274170770128288837881861270954241788952309547728846420690734917325238304912009570939209577462990605292040066661655619666748698512567459060356577704584695986053391281019013707786751544468923380682040498897957652037547477757545465071443781267104825304541880911084483901339176993038390059877606190881653522945933341280794535962652583490537109578560893638,
  920217641391389699094157396677857989309333985648259838628757658609117454196016133442039734334616907745215116010783967698530557478038932977503086478839893046299380434082122795966128523392513660084016451375996374017836640765655206886919897214013053873224648886769673347141386652728499098743727505562737610001651590813510998806899706649910242346512723332845961376284032321626193801305470667723228869396208190355977621,
  979923086577240528056389110307930361015633249953447897236519736302990687652571963663481449176789158471513329334929198931703454283567238074290791899042487319786759413894548307606614098875392141366253405733350278748150914840766514426796501415872574097991005421358281291389002182014916044826140839696858121883298185083803438158481471243678857239331353139129987328833139490007242059072114538491384994957518723986343864,
  332785088566933214948104357660365088563994766481189294051173068843441164236290555355529479253895783953585608752854786335616330821848420771987026192923242113493910674930228154348664820342661761438720855172863572385416589196552067668444675440625760033515684553562052804074004718983534074]

private def model_packet5 : ClippedChartReplay 128 91 7 1 where
  core := ⟨⟨(359019739/313100000:ℚ),(3690505539/1565500000:ℚ),(877/1250:ℚ),(153495053709/625000000000:ℚ),(1707466409533/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP253D80N128 (by decide) (253/173:ℚ) supportWords_packet5[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(178773/50000000:ℚ),(178773/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969245146363/10000000000000:ℚ),(1408967/50000000:ℚ),(178601/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(79387/5000000:ℚ),(178773/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1993849030861/2000000000000:ℚ),(79311/5000000:ℚ),(1408967/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(79387/5000000:ℚ),(79387/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9969245146363/10000000000000:ℚ),(178601/50000000:ℚ),(1408967/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1987710673361/2000000000000:ℚ),(2815239/100000000:ℚ),(2815239/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet5 : ClippedChartTree 91 7 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367293398221884430949755895192213140095665951334944972126919364453441489506271219109340577026334709520985836558445006187880339345528189630951466354322068780258605999806985935511538871391517341326153001101732223342639682537416370155684803996471552 (-3035769136754639334637299/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367263235875348308301317963055596763049422884852407769011957815113662407476104272453214781195234750348335616695629019489395115781184486680275309204278640910090154512413139863261315738798255642376259318405270352855575082872302634485428446747611392 (-1214296776094670885853627/313100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368678574032589668115055074060767692914279481492870201698070962137332513089514034685992261361870457472230100807498051364333021279047902442899816440171362026759718634470963962576619016597575089233720914368876762828276427201215909690210343946211584 (-1214807200332027473103627/313100000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367324836868058686247036234674626069641216833905945969088123175649403279956675859228467510884595242610102806703078045206350842235158394363656312225284626860880891225098390562877855098943091733979471420557664444916591459916868328584263497773928705 (-1214318993274414187203627/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367420689575531474000263105128008761687990166196426595988211485254566214438504472763313169296836915652721995001295707415898587185357005156632695829732460645740595386597384487520755447753567562837624077887599328766097142272180021580149193293091073 (-6071767906060791010574373/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368659898382791547876965688482295316272123406582195196504544186266451646954806013447242627434951597254887587623090298971214317923067822325874017443182742200101308672314452391626810076785150498655732193045892593414935501305355842705731478904033537 (-1518500530328522489845209/391375000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3361369518571555163297168984566815258388386502645688213523043335648888175154284640496853516530990307688510183079966679904918104313219279083500468260208059637695428337946566367711377956814503884336919808891213507332711526679176127648656526562771074 (-6060856999164223040287299/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3364497833170899719670615455340231322635742522065905904551182212979398046838055502689451340112384182702313416563443595098258273958897932329648701615143865216943726013742394882746813377936328363612423448244730562993091972133580491468836433682419842 (-3033248803879988633887299/782750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368090512462858801315653673446740588094845306182885642929312660634313716637490981788643455666704962177922545523854942470435139882108858807274136817854551252404012754075714649179337708376598489766133557613878865294364796507229915652431805920551042 (-6072975558016411916137299/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367992107156111275329215235480156894288337371114790157010574607257026131772776804580494575049499328495611396242729494477196440230734403019646935073045121793443850525947381316245618690844752485477138676022705501776267162228422908988586301992624258 (-6072798212491172397203031/1565500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3367700068961496368183916386562535969771149469049887892761860784522047013591719389406109681299037500048697683381524884369847500252683269866614003532618949365165328410822325768928238164743363647398785725629973845671385599023157795774066166068310146 (-6072271587439297221224373/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367766280261059960612062476395026365859505694338243387397047278073127599637503387598343935544375027035817081968750416230312164697790460911199664775619048751392566739626224572824582549013833952596417183006929451501397112561517482217275843654758530 (-3036195479404173866323497/782750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3356786795417901591862879698646642935872573859899445873118733129083537444423747523466540059788898702305334048317134108828706085529033599909330746850978099916547243258690292665179798414535256182386547663055744754645739182111168922142853226938949762 (-189143561611117029183903/48921875000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3358541707419523784251819493180619248671132036358501039409998811701451789781706618374615265119808174103034481587362761225955093747187298552617320761047504918538933448817414148505068842531575751377732712142623792997351350429007287561218854349475970 (-6055758404291003360131689/1565500000000000000000000:ℚ) true)))

private theorem cap_checked_packet5 : ∀ j,ClippedCapPowers.Valid (model_packet5.capPower j) (model_packet5.caps j) (101/32:ℚ) := by
  decide +kernel

private def supportIndex_packet5 {n : ℕ} (start : ℕ) (bound : start+n≤91) (j : Fin n) :
    Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet5 : ∀ j : Fin 64,((model_packet5.core.support (supportIndex_packet5 0 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough91_packet1 : ∀ j : Fin 27,((model_packet5.core.support (supportIndex_packet5 64 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem support_checked_packet5 : ∀ j,((model_packet5.core.support j).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet5 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet5 offset
    rwa [atIndex] at valid
  by_cases h91 : j.val<91
  · let offset : Fin 27 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet5 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough91_packet1 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet5 : ClippedChartTree 91 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367293398221884430949755895192213140095665951334944972126919364453441489506271219109340577026334709520985836558445006187880339345528189630951466354322068780258605999806985935511538871391517341326153001101732223342639682537416370155684803996471552 (-3035769136754639334637299/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367263235875348308301317963055596763049422884852407769011957815113662407476104272453214781195234750348335616695629019489395115781184486680275309204278640910090154512413139863261315738798255642376259318405270352855575082872302634485428446747611392 (-1214296776094670885853627/313100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368678574032589668115055074060767692914279481492870201698070962137332513089514034685992261361870457472230100807498051364333021279047902442899816440171362026759718634470963962576619016597575089233720914368876762828276427201215909690210343946211584 (-1214807200332027473103627/313100000000000000000000:ℚ) true))

private theorem packedTree0OK_packet5 : packedTree0_packet5.check model_packet5 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet5 : ClippedChartTree 91 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367324836868058686247036234674626069641216833905945969088123175649403279956675859228467510884595242610102806703078045206350842235158394363656312225284626860880891225098390562877855098943091733979471420557664444916591459916868328584263497773928705 (-1214318993274414187203627/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367420689575531474000263105128008761687990166196426595988211485254566214438504472763313169296836915652721995001295707415898587185357005156632695829732460645740595386597384487520755447753567562837624077887599328766097142272180021580149193293091073 (-6071767906060791010574373/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368659898382791547876965688482295316272123406582195196504544186266451646954806013447242627434951597254887587623090298971214317923067822325874017443182742200101308672314452391626810076785150498655732193045892593414935501305355842705731478904033537 (-1518500530328522489845209/391375000000000000000000:ℚ) true))

private theorem packedTree1OK_packet5 : packedTree1_packet5.check model_packet5 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet5 : ClippedChartTree 91 7 1 :=
  .split 0 false packedTree0_packet5 packedTree1_packet5

private theorem packedTree2OK_packet5 : packedTree2_packet5.check model_packet5 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet5,packedTree1OK_packet5⟩

private def packedTree3_packet5 : ClippedChartTree 91 7 1 :=
  .leaf (decodeClippedLeaf 16 3361369518571555163297168984566815258388386502645688213523043335648888175154284640496853516530990307688510183079966679904918104313219279083500468260208059637695428337946566367711377956814503884336919808891213507332711526679176127648656526562771074 (-6060856999164223040287299/1565500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet5 : packedTree3_packet5.check model_packet5 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet5 : ClippedChartTree 91 7 1 :=
  .split 1 true packedTree2_packet5 packedTree3_packet5

private theorem packedTree4OK_packet5 : packedTree4_packet5.check model_packet5 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet5,packedTree3OK_packet5⟩

private def packedTree5_packet5 : ClippedChartTree 91 7 1 :=
  .leaf (decodeClippedLeaf 16 3364497833170899719670615455340231322635742522065905904551182212979398046838055502689451340112384182702313416563443595098258273958897932329648701615143865216943726013742394882746813377936328363612423448244730562993091972133580491468836433682419842 (-3033248803879988633887299/782750000000000000000000:ℚ) true)

private theorem packedTree5OK_packet5 : packedTree5_packet5.check model_packet5 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet5 : ClippedChartTree 91 7 1 :=
  .split 2 true packedTree4_packet5 packedTree5_packet5

private theorem packedTree6OK_packet5 : packedTree6_packet5.check model_packet5 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet5,packedTree5OK_packet5⟩

private def packedTree7_packet5 : ClippedChartTree 91 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368090512462858801315653673446740588094845306182885642929312660634313716637490981788643455666704962177922545523854942470435139882108858807274136817854551252404012754075714649179337708376598489766133557613878865294364796507229915652431805920551042 (-6072975558016411916137299/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367992107156111275329215235480156894288337371114790157010574607257026131772776804580494575049499328495611396242729494477196440230734403019646935073045121793443850525947381316245618690844752485477138676022705501776267162228422908988586301992624258 (-6072798212491172397203031/1565500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3367700068961496368183916386562535969771149469049887892761860784522047013591719389406109681299037500048697683381524884369847500252683269866614003532618949365165328410822325768928238164743363647398785725629973845671385599023157795774066166068310146 (-6072271587439297221224373/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367766280261059960612062476395026365859505694338243387397047278073127599637503387598343935544375027035817081968750416230312164697790460911199664775619048751392566739626224572824582549013833952596417183006929451501397112561517482217275843654758530 (-3036195479404173866323497/782750000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet5 : packedTree7_packet5.check model_packet5 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet5 : ClippedChartTree 91 7 1 :=
  .leaf (decodeClippedLeaf 16 3356786795417901591862879698646642935872573859899445873118733129083537444423747523466540059788898702305334048317134108828706085529033599909330746850978099916547243258690292665179798414535256182386547663055744754645739182111168922142853226938949762 (-189143561611117029183903/48921875000000000000000:ℚ) true)

private theorem packedTree8OK_packet5 : packedTree8_packet5.check model_packet5 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet5 : ClippedChartTree 91 7 1 :=
  .split 1 true packedTree7_packet5 packedTree8_packet5

private theorem packedTree9OK_packet5 : packedTree9_packet5.check model_packet5 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet5,packedTree8OK_packet5⟩

private def packedTree10_packet5 : ClippedChartTree 91 7 1 :=
  .leaf (decodeClippedLeaf 16 3358541707419523784251819493180619248671132036358501039409998811701451789781706618374615265119808174103034481587362761225955093747187298552617320761047504918538933448817414148505068842531575751377732712142623792997351350429007287561218854349475970 (-6055758404291003360131689/1565500000000000000000000:ℚ) true)

private theorem packedTree10OK_packet5 : packedTree10_packet5.check model_packet5 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet5 : ClippedChartTree 91 7 1 :=
  .split 2 true packedTree9_packet5 packedTree10_packet5

private theorem packedTree11OK_packet5 : packedTree11_packet5.check model_packet5 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet5,packedTree10OK_packet5⟩

private def packedTree12_packet5 : ClippedChartTree 91 7 1 :=
  .split 0 true packedTree6_packet5 packedTree11_packet5

private theorem packedTree12OK_packet5 : packedTree12_packet5.check model_packet5 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet5,packedTree11OK_packet5⟩

private theorem tree_checked_packet5 : tree_packet5.check model_packet5 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet5=packedTree12_packet5 from rfl]
  exact packedTree12OK_packet5

private theorem numeric310Signed330BoxG2S9Grouped4Support16 (p : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet5.core.parameters p X model_packet5.core.orders model_packet5.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet5.core.signs i (model_packet5.core.orders i 0))
    (bank : ∀ j,(model_packet5.bank j).eval (chartPoint p X)≤(model_packet5.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet5.core.orders model_packet5.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(101/32 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet5.core p (101/32:ℚ) (253/80:ℚ) (253/173:ℚ) supportGrid310SharedP253D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP253D80N128,support_checked_packet5,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet5,asRow,Row.eval]
    simp
  exact tree_packet5.sound ⟨hCore,cap_checked_packet5,bank⟩ ranges tree_checked_packet5




private theorem physical310Signed330BoxG2S9Grouped4Support16 (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet5.core.parameters.k:ℝ) (model_packet5.core.parameters.A:ℝ)
      (model_packet5.core.parameters.d:ℝ) X model_packet5.core.orders model_packet5.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet5.core.signs i (model_packet5.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet5.core.signs i (model_packet5.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet5.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3690505539/1565500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet5.core.parameters.k := by
    change (1:ℝ)<(((359019739/313100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet5.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet5.core.parameters.firstTail:ℝ)=(778495053709/625000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)=(778495053709/625000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet5.core.parameters.firstTail:ℝ)+(model_packet5.core.parameters.secondTail:ℝ)=(14163387268877/10000000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)+(((1707466409533/10000000000000:ℚ):ℚ):ℝ)=(14163387268877/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (101/32 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(778495053709/625000000000:ℚ)) (y:=(2:ℚ)) (p:=(101/32:ℚ)) ⟨778495053709, 625000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14163387268877/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(101/32:ℚ)) ⟨14163387268877, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet5.core.signs i (model_packet5.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG2S9Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP507D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229116207313, 10229116207316), (10459863540573, 10459863540576), (10692228633602, 10692228633605),
  (10926198428321, 10926198428324), (11161760163211, 11161760163214), (11398901362357, 11398901362360), (11637609825054, 11637609825057),
  (11877873615934, 11877873615937), (12119681055579, 12119681055582), (12363020711586, 12363020711589), (12607881390066, 12607881390069),
  (12854252127547, 12854252127550), (13102122183248, 13102122183251), (13351481031714, 13351481031717), (13602318355787, 13602318355790),
  (13854624039890, 13854624039893), (14108388163613, 14108388163616), (14363600995572, 14363600995575), (14620252987546, 14620252987549),
  (14878334768851, 14878334768854), (15137837140965, 15137837140968), (15398751072367, 15398751072370), (15661067693594, 15661067693597),
  (15924778292500, 15924778292503), (16189874309702, 16189874309705), (16456347334213, 16456347334216), (16724189099244, 16724189099247),
  (16993391478170, 16993391478173), (17263946480652, 17263946480655), (17535846248906, 17535846248909), (17809083054115, 17809083054118),
  (18083649292974, 18083649292977), (18359537484358, 18359537484361), (18636740266123, 18636740266126), (18915250392011, 18915250392014),
  (19195060728673, 19195060728676), (19476164252794, 19476164252797), (19758554048323, 19758554048326), (20042223303793, 20042223303796),
  (20327165309740, 20327165309743), (20613373456209, 20613373456212), (20900841230336, 20900841230339), (21189562214024, 21189562214027),
  (21479530081685, 21479530081688), (21770738598062, 21770738598065), (22063181616122, 22063181616125), (22356853075011, 22356853075014),
  (22651746998084, 22651746998087), (22947857490986, 22947857490989), (23245178739806, 23245178739809), (23543705009275, 23543705009278),
  (23843430641032, 23843430641035), (24144350051933, 24144350051936), (24446457732418, 24446457732421), (24749748244923, 24749748244926),
  (25054216222341, 25054216222344), (25359856366531, 25359856366534), (25666663446863, 25666663446866), (25974632298817, 25974632298820),
  (26283757822609, 26283757822612), (26594034981866, 26594034981869), (26905458802339, 26905458802342), (27218024370642, 27218024370645),
  (27531726833038, 27531726833041)
]

private def supportGrid310SharedP507D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP507D160N64[i.val]!⟩

private theorem supportGridValid310SharedP507D160N64 : supportGrid310SharedP507D160N64.Valid (507/347:ℚ) (507/347:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[865372079409990440478793841238636073264995977447397188863082432585753811931902500594657131373342646430695766774685913634458004826231814824082260668924930509141002822025778644526169903826375340986168246320307256850936228046094111003631529687801985404470300523819276343464561114187455607133648497316260586461533992763448723278999312156433208166982670925210207510805775372018862684174923428568179424925282687989073076,
  972556246689994983972266397384555797678212106414547680943208348040804080266575859541319907879438225224633290645982752322771529449696017192998187801796705474915824153074450581486418842795907082538520142807212225718834382220419270960869558470368752276015930603149109646095908327288628772511216794603349773561555519080170085328984868366874008552534218469230030390869516741578357352680011352944053152401479079432959019,
  917934079991372431123304824716810426901528960843855159318694396342176659116626231079193011931551364094925029135531592807876117989665538175674428575579043700826509410414529739484274529373781486641979038917270230056833614678417722757302126595424087544571449215936934744041562438240499658793632663759148788204977829372901352202873736959197829871144264652317708064341821804386233812741735207295809130316444878466583217,
  399538576947318002242046183640217217379437403712107293867830448595676015704508465345669375138242594089929115124223107859204170645478236742526440672140339648932356938798617087250346149032634622242163191010967384139387432789768651979187230005669513513537426949514451380828084811100960627358698905296008435108979578278469302005449513765337040225123402916927430199597598977143180089046071605346568490070904584983602533,
  925929045439735840893171650226652950461647117898635639420312395446105862664796854633400112098228271684373658008532104791095495557083526774100301567546163948898689342236456591220075329005867589116156332753607248167149319951531852313792857608054248491077669275214494225750875877213722889176589267094125524002794781422889485615557856124367708695758004281894313553874209016635977475867602924202823376729331132079555211,
  25856444686964288206702740372489407370071274328319172425544185505621596022072767011233358550586857528914218653223941233748550691676061871992431879534388423000639001814707960206793193698665594047153405412207733230472591376288013172299069105345386549028446470046918717924045010315620879424629594390201536905436734]

private def model_packet0 : ClippedChartReplay 64 92 7 1 where
  core := ⟨⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP507D160N64 (by decide) (507/347:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000373/625000000000:ℚ),(352233/100000000:ℚ),(352233/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4984765629483/5000000000000:ℚ),(2789733/100000000:ℚ),(351899/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004483/5000000000000:ℚ),(1570983/100000000:ℚ),(352233/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4984765629483/5000000000000:ℚ),(784749/50000000:ℚ),(2789733/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004483/5000000000000:ℚ),(1570983/100000000:ℚ),(1570983/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4984765629483/5000000000000:ℚ),(351899/100000000:ℚ),(2789733/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9939124226941/10000000000000:ℚ),(2787097/100000000:ℚ),(2787097/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 92 7 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378154239292614230542745902741000636603481377354393986744331985708637175269223168088267545567488413922522012017919983608471377892862333763014599005160752638783920511959985973510827771586943616570433561389008887254306748970891290419235561710366976 (-43346470096205614042179/11140625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3377882647939131466355814309320705552520423170776058595750233219106340937162923663941404070968124188948012300939141952739978403468264996813248802183266751496234462033750490017833288684030570625402614784464047551468427830018269725996998858118664321 (-43342984862327884652607/11140625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379389020121540386511290022342465753553921906501001336375790993152287811066171338476453043778447262530990372611580861720824071000413682130731643792546063687289066451254496246847923896623123060502256242824631379099062168478990327116016392911794432 (-13875940728730707464427/3565000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378213886765470568341081229957672909327100138868528104687789165943652438578362197324067655289920604658977641888185238389374560041011854788640237304065552714643772235937255345462853062572763134324814143107448979861157296321286971617615560797139201 (-693555746526425789256531/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378204692198694550741947615432295349828308849832115049553349412873582120482579662895681205654055475858895095488819614267872819646037929627602617376068697238031944521424155093412458458761133594347452163718643548862525801133423577119854148821266689 (-693553874820154545414819/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379446870356132099312436368340164575304014530449522027462820397629136615732201876628205841080856166754129779333137894609116350870510964712987883688232439980776643011508261621976153746671266131930783450863258094399202765061466673279580544398340353 (-693808891919584121069457/178250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3369725217876169875292229225745458844672619482313209686853457210867431880993552716672883496171128150066122558439373052303794183167972377853990173014033794040490876008460001060126350056418822795719607592295596998768561350465381009502066710912250114 (-345906506256396848214819/89125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3371705852585117354556090170234276990778114178908366711585995327659621512935117392687232333478382519278883242300663895966267142183142364024505943348463817524030617625491981891005023675535826594036300340435038950599598349561930082327773562722398466 (-692219637625080867939819/178250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378996518912598884638120594182153100967986373576895686917989750913124958069618803294208592231768747106083421962886398158848543495852711637552553283446025737398682687538373701034813236919290534276434905619942856337267893835949765713269830860628098 (-693716447869694563731531/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378816560663705466934350658911550437264057377342045716553173649955266816659502170863949101482758912610952367798526569139128153970063199072414297785041012914041875732288370804214121655895637250662006054495666486308780899587050384840690970227683458 (-693679481126102354739819/178250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3378595578497890294429569631271189118953548857667088032206540592539231218955674659397681182067360183006789601712198714036617600195131392580610724625526458020026552481564619361136423901426254594375709235800505236245545435463408185038621492988477570 (-346817061951799947114819/89125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378688852559157059994233050506305167118590948397633739360800523710893166821062127789774088887872959835402460657068116461930615461580856717099126925946262197264227469459701109987400209435608480196555104126355531881625521054296124739467877175689346 (-1387306523923649514028089/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3367535374214390160845936907145207956329013664713163309034320884765654318650491091931059343659148146782619070311990799693771798880941326094130370122668907903902859430168871295602314603524638878913968250414305439811992846285572911771667408436785282 (-691363423153800470894457/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372286230310091671820349697678599287964575733444655449376062198175983713284507627937002622181496062695358314449897731743134049040484322448157896755086791166304996552005492702157104269552165958715706651691555220229135748569760997245439012476104963 (-692338793244903880844457/178250000000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (253/80:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤92) (j : Fin n) :
    Fin 92 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough92 : ∀ j : Fin 28,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet0 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet0 offset
    rwa [atIndex] at valid
  by_cases h92 : j.val<92
  · let offset : Fin 28 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough92 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 92 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378154239292614230542745902741000636603481377354393986744331985708637175269223168088267545567488413922522012017919983608471377892862333763014599005160752638783920511959985973510827771586943616570433561389008887254306748970891290419235561710366976 (-43346470096205614042179/11140625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3377882647939131466355814309320705552520423170776058595750233219106340937162923663941404070968124188948012300939141952739978403468264996813248802183266751496234462033750490017833288684030570625402614784464047551468427830018269725996998858118664321 (-43342984862327884652607/11140625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379389020121540386511290022342465753553921906501001336375790993152287811066171338476453043778447262530990372611580861720824071000413682130731643792546063687289066451254496246847923896623123060502256242824631379099062168478990327116016392911794432 (-13875940728730707464427/3565000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 92 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378213886765470568341081229957672909327100138868528104687789165943652438578362197324067655289920604658977641888185238389374560041011854788640237304065552714643772235937255345462853062572763134324814143107448979861157296321286971617615560797139201 (-693555746526425789256531/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378204692198694550741947615432295349828308849832115049553349412873582120482579662895681205654055475858895095488819614267872819646037929627602617376068697238031944521424155093412458458761133594347452163718643548862525801133423577119854148821266689 (-693553874820154545414819/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379446870356132099312436368340164575304014530449522027462820397629136615732201876628205841080856166754129779333137894609116350870510964712987883688232439980776643011508261621976153746671266131930783450863258094399202765061466673279580544398340353 (-693808891919584121069457/178250000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 92 7 1 :=
  .split 0 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 92 7 1 :=
  .leaf (decodeClippedLeaf 16 3369725217876169875292229225745458844672619482313209686853457210867431880993552716672883496171128150066122558439373052303794183167972377853990173014033794040490876008460001060126350056418822795719607592295596998768561350465381009502066710912250114 (-345906506256396848214819/89125000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 92 7 1 :=
  .split 1 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 92 7 1 :=
  .leaf (decodeClippedLeaf 16 3371705852585117354556090170234276990778114178908366711585995327659621512935117392687232333478382519278883242300663895966267142183142364024505943348463817524030617625491981891005023675535826594036300340435038950599598349561930082327773562722398466 (-692219637625080867939819/178250000000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 92 7 1 :=
  .split 2 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 92 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378996518912598884638120594182153100967986373576895686917989750913124958069618803294208592231768747106083421962886398158848543495852711637552553283446025737398682687538373701034813236919290534276434905619942856337267893835949765713269830860628098 (-693716447869694563731531/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378816560663705466934350658911550437264057377342045716553173649955266816659502170863949101482758912610952367798526569139128153970063199072414297785041012914041875732288370804214121655895637250662006054495666486308780899587050384840690970227683458 (-693679481126102354739819/178250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3378595578497890294429569631271189118953548857667088032206540592539231218955674659397681182067360183006789601712198714036617600195131392580610724625526458020026552481564619361136423901426254594375709235800505236245545435463408185038621492988477570 (-346817061951799947114819/89125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378688852559157059994233050506305167118590948397633739360800523710893166821062127789774088887872959835402460657068116461930615461580856717099126925946262197264227469459701109987400209435608480196555104126355531881625521054296124739467877175689346 (-1387306523923649514028089/356500000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 92 7 1 :=
  .leaf (decodeClippedLeaf 16 3367535374214390160845936907145207956329013664713163309034320884765654318650491091931059343659148146782619070311990799693771798880941326094130370122668907903902859430168871295602314603524638878913968250414305439811992846285572911771667408436785282 (-691363423153800470894457/178250000000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 92 7 1 :=
  .split 1 true packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 92 7 1 :=
  .leaf (decodeClippedLeaf 16 3372286230310091671820349697678599287964575733444655449376062198175983713284507627937002622181496062695358314449897731743134049040484322448157896755086791166304996552005492702157104269552165958715706651691555220229135748569760997245439012476104963 (-692338793244903880844457/178250000000000000000000:ℚ) true)

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 92 7 1 :=
  .split 2 true packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 92 7 1 :=
  .split 0 true packedTree6_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree11OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree12_packet0 from rfl]
  exact packedTree12OK_packet0

private theorem numeric310Signed330BoxG2S10Grouped4Support16 (p : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(253/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (253/80:ℚ) (507/160:ℚ) (507/347:ℚ) supportGrid310SharedP507D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP507D160N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG2S10Grouped4Support16 (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9222434667/3921500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((81904297/71300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12450515990653/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)=(12450515990653/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(1415364768719/1000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)+(((1703131696537/10000000000000:ℚ):ℚ):ℝ)=(1415364768719/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (253/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12450515990653/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(253/80:ℚ)) ⟨12450515990653, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1415364768719/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(253/80:ℚ)) ⟨1415364768719, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG2S10Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((291254637/257300000:ℚ):ℝ) ((3084356037/1286500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((887355589/778100000:ℚ):ℝ) ((9237751389/3890500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1781507017/1559300000:ℚ):ℝ) ((18467844417/7796500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((359019739/313100000:ℚ):ℝ) ((3690505539/1565500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((81904297/71300000:ℚ):ℝ) ((9222434667/3921500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG2S2Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG2S6Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG2S7Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG2S8Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG2S9Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG2S10Grouped4Support16⟩

#print axioms solution
