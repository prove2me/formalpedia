-- Prove2me | solution 1 for Hlawka310.collision_cases_46_50_71
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T18:40:40.684461+00:00
-- url     : https://prove2.me/submissions/923a9ae1-9c20-4bba-9a00-162b14da2dda

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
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





private theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000











private theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false




private theorem frame310_order {a p : ℝ} (aPositive : 0<a) (h : a≤p) :
    frame310K a≤frame310K p ∧ frame310Q p≤frame310Q a := by
  have inv := one_div_le_one_div_of_le aPositive h
  unfold frame310K frame310Q affineFrameK affineScalarQ
  constructor <;> linarith only [inv]

/-- A left-endpoint replay frame keeps the same ordered chart and its true physical deficit. -/
private theorem orderedChart_at_frame310_left {a p d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p (frame310K a) (3*frame310Q a) d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have compared := frame310_order (by linarith only [ha]) hap
  refine ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp chart.raw compared.1) ?_,
    chart.permutation,chart.main,chart.ordered⟩
  linarith only [compared.2]

private theorem orderedChart_at_frame310_of_constants {a p k A d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p) (hk : k≤frame310K a) (hA : 3*frame310Q a≤A)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p k A d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have localChart := orderedChart_at_frame310_left ha hap chart
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp localChart.raw hk) hA,
    localChart.permutation,localChart.main,localChart.ordered⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228077524619, 10228077524622), (10457755635690, 10457755635693), (10689021058540, 10689021058543),
  (10921860825779, 10921860825782), (11156262265751, 11156262265754), (11392212991589, 11392212991592), (11629700890822, 11629700890825),
  (11868714115506, 11868714115509), (12109241072839, 12109241072842), (12351270416238, 12351270416241), (12594791036839, 12594791036842),
  (12839792055409, 12839792055412), (13086262814623, 13086262814626), (13334192871714, 13334192871717), (13583571991441, 13583571991444),
  (13834390139391, 13834390139394), (14086637475563, 14086637475566), (14340304348246, 14340304348249), (14595381288154, 14595381288157),
  (14851859002814, 14851859002817), (15109728371198, 15109728371201), (15368980438570, 15368980438573), (15629606411553, 15629606411556),
  (15891597653394, 15891597653397), (16154945679421, 16154945679424), (16419642152683, 16419642152686), (16685678879760, 16685678879763),
  (16953047806741, 16953047806744), (17221741015346, 17221741015349), (17491750719216, 17491750719219), (17763069260320, 17763069260323),
  (18035689105518, 18035689105521), (18309602843233, 18309602843236), (18584803180260, 18584803180263), (18861282938680, 18861282938683),
  (19139035052890, 19139035052893), (19418052566736, 19418052566739), (19698328630751, 19698328630754), (19979856499485, 19979856499488),
  (20262629528926, 20262629528929), (20546641174017, 20546641174020), (20831884986248, 20831884986251), (21118354611330, 21118354611333),
  (21406043786957, 21406043786960), (21694946340623, 21694946340626), (21985056187530, 21985056187533), (22276367328547, 22276367328550),
  (22568873848244, 22568873848247), (22862569912987, 22862569912990), (23157449769089, 23157449769092), (23453507741022, 23453507741025),
  (23750738229687, 23750738229690), (24049135710727, 24049135710730), (24348694732903, 24348694732906), (24649409916512, 24649409916515),
  (24951275951852, 24951275951855), (25254287597738, 25254287597741), (25558439680053, 25558439680056), (25863727090351, 25863727090354),
  (26170144784491, 26170144784494), (26477687781319, 26477687781322), (26786351161377, 26786351161380), (27096130065660, 27096130065663),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP16D5N64[i.val]!⟩

private theorem supportGridValid310SharedP16D5N64 : supportGrid310SharedP16D5N64.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[613520688637929068755740831237230505185665103001541807849016664892858971346175676241165743558151691800196529328382533300773254416507020164253718637416437630813787534112211035711639157151311844939461008325470041699031855110827207773453551111349554118446359660478997197858149505612588424333649053201515225891037456930309085906658056944472919200002273508611121502424659708543826611094722451440960100636099025034601168,
  570711309293517618259774753518019247294572540016880375822189854526267672674060770960571917529202784301313434588442773688915535958152515278899399999168808813965151226513970384402743738725778739393297383231755739267035629546644169565420803841049895843318296514405675688413428613535008599243655558480138271469555699795632749097601889389228158219613674503396941088563031121023959496417475474410338333056151733625514052,
  649967302373382845897302616650796319137575296090805736365684082836922670566202206693588914295118573541751629763683383587360989593754037472860387557205962342178654567897345059118351878424082602929896222692344736950589363738797589812742766709809087727142249111044835777082282723932129924161425047053911423300855177725388485754837642185262613421539203559365669827992395117390196708997721743279374721650154267629708828,
  916707871508848777314000576755213013780669211932722752560625531502936372279315784036598615666540366357807001739865731222163236624464015669170421707443137592019563875441728502514267916900038999172396819865069187545928584660071426591190229755093835399835470445535809995893738164910115582775705422111248532675768824805708521183848082152030825037588794229578061816278666270070777202126524046076536298353497656862671274,
  213100054427626231267857247033798044502506506874789620366589758725954479934727905624853815415639443752966612204761577460796803186902447983059318992482011069596226265399153126608408022008421406522885903594682033841256052807725702768404741925155319513448536504020789359903372188170035590734102698435396736321431651584811294176541855197254524930103069295928650680293426846893670745532270857843836520135938296578869602,
  501161004653909522284272001053438947478493439621775389759600051752719969876305064357320984596660172723435023232162229344039887074012513549223382533653744721689581423164216196527541877300704863892648374001363462755579764502065088384378183732325061416641168590897255981195369141757062450529442129311787372164717726814837464040247519328667114789448198940768920327152221282404927609299784651635108551417104948545779127,
  562850921649278371673160719346944126611503124588573472944014291582187828148433807978318328592434365704843657817601286540134039982757363472982396207030962515144542415263773538310976643346819458362260531750397414553017531738911557258387825993005691424971764112380627225163436434947739538850352662624254695293847866053269771978383481872466109115740468920446186537191172874514695628911000504732448163283847209038818327,
  618507257159109561218667431943368115220515885969189268960999613501594947508214990941671227995169287718170695111377156537076822984622828840484830529939463307338737874949350748525638921064541507924379641007610809506380697823796691886062168757636727442122717343090994138626545507073012321576187736142191640118574009294688779725418953340904842882190569203934436688201997252072514992991983209040777680181788357209989072,
  614548667241236232934198518583577840954026224760593404104784368051545878881822490669120165201967332862594860664656618265092459952737962127256814522185908628857447199679822706155295698601813507137945282151046591677223868746470195623729606492311048227021286888369278109717896522559686068538885815853325082365100890821316632721826126790277722192805478937484120283458684247505434975500414405898287778548817473403636767,
  322690543161382278179034220041062603205513889473505723326395693587345891039481787535588777317796526746749404258948215920563581776819112201237925909029711899665504307356333448920119339662484860864525004623730779249563486296677919659038959724273126705824728550247465844496190959649500541660312766648717948761537196907205062941947201955635066329606086047391549568135973508215523244265668827365465596969515811006118720,
  700312098189402586215400543867556077258545131202990678543642895810960952340307323914703717746626164305772164676262988495323641352942236361406825253959311328875773149828001873032982756749729752226312190346025954525886632694387640974217514142072329102000621772906232711863305125167948371416243836442270937543819892318042943921079538454633757293626897954242575799367363426548219839523724260951664191166264920077373200,
  583832723538682524283693675004099415070577280554349490145539937902531693660394307977418604157959456430304465570282469630127821474288318531202357984974469538228927751031937800601021017645010193271733783595331002604527502396231042051750103604834087798993348565811015765538474983663538903327087836868679097123840831054780788759475957709388793269902620788926727085072486823953728765123942182211121222053829043681343207,
  490560434174510210269665647984413662026945996901707766364604894513101961454202055872757908817415113464035423065255265551065137687897330110643631136639938785662010701061924103745967399161219057562435606304258562123402958081206825405599765459628169087825574844201127840515057995680898365504193602847009395063651370389226455782000546041305656593592584467176385902118460198861682784922898026374024392585810288115040171,
  530912676704074687068145185033571498601425319545451989222783845767078773450879895167107071267119736960729010340558208234514441140419380552353223647027067457754082114105956814430701239081319190931380633348950205808666626177067852440617035189952975711259514745823578633803023847772607246502659870430307260125929673394376354419968686301095618114562380129958485535487472454378855235930699884497658977003294287869574933,
  616155701528818308698982390859841785339044456902991911336321465099477008598802266662723495537440738600404457202592043684702451478524722195843184009280208111091273154323958491918417887448482810122195762880959113817329782953643194795065017730685074830587250370308471771302243180441354953047009409697432097416734956280340637558951489013284165223502755072067259848757840672092953967874055593394505112088438087410817743,
  799018533312806772094811926427807626979491537355162005550663833036235033780321004969391853830941692337550859038855083856556094481476734261310468867457105447381276182000383064295497569172037633841397947295090051042991280964975842059581066867370553203200668906227992619347256284084452097556538746763594948958427712345498189793896251018965974993176020641156005102883266590391104582651594675578601864590010396143762492,
  1195419421481225387174130458901921760423023334152179627706843004241630262766931384186320068294931790515191117609438256693966211178]

private def model_packet0 : ClippedChartReplay 64 261 35 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 261 35 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1085103545012867834906022801642553573855813129011397172365314141859760112182605473827369470946811016503873514253035440903544622056760754176227378079561431203232290716925989549067231920652895624245364174345489734064435482722224575599496603839136000 (-941502108657166121439/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1289393925557626579182446212731092165938839301829577087766820047109809404659120374855380445020339809452212146308243688572445311479959699305976240654191407653437491619449767644227292757132754398674240270436002247766122465279459166697689764904444034 (-464393546010506552259/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 938595338427926043291022548598116358166536968071308734288333972520749038118657685577486630257898582757229919095905067912908856589632272691454215939196393598654204070368517169201299623635822161888193344673537295648683099889284245646494140305670400 (-117268642846704591/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3098332941089732944160044423571195130987275290048542076616119596633258149440320922883947356336899358213523885313987919204298888591463490858968978014076544909039632490200194303622839645665476385503389610516773936842410626192627677991048450302533762 (-446069779367240079/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 304572108947576208063433231992345269642067493065277434245874163336970624560065088873672830716594195581742502522817675090694702487857745916955307522321672718095082100209912399955026416521960417567650401023653691091354105173012208267929481568485636 (-470333800969010566233/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 389217420927504075969000710447983233874046991067530109231429437659038756765381898216568800739554614971604426330157983291478473213669351883689442552333367637251293005261359981000697056592179580773140955852892439446711617972884544642412577543774465 (-29380689916561068129/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1207312022329307220577558230815870910904029123994888862118194272173225283770156366076577080064153576700898918213850115899406877008163571504442769987554225931944011589580026212332586625747077072529310566150840793251825712975669063122413053669073026 (-74837960231576466363/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 818631325188367612977079013727935596714823234428152389657020537123272806255440489712788926150427591272754277514004192186444471973713404916043886238917121469649101327910052151741890318552091371797323750611681198247734276277050566734674561976926466 (-1860513259954103561997/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 945576593257563572563834026386642460846771988317445173792795656299845995347920444952059490276113930029467825646564021146409726067312424032583109533971284130051161010820707337566802822598896112807622167176010196083029478683175772322939303391703296 (-117656171808455702949/31250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1754877412015898186838901042418617650184606181984832425035940335345701798290307869433590688575403680779457210135248629519013048245334362510135946925217452839457709601769759641013473099056745162998921034230269629420583361648922008162381017926545538 (-938552280374079306801/250000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 535592189082993704304721317139559632156207298113481697181298772793702334077282992523508233930865531957732636740107288121484094581809573761271111605621279905258948623089396908333663369197243967918155935438022546560373389518527918206221147431706881 (-376195449469320965523/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 693074775312544081832788083096795920816310636922113582168723427828841093731731199015590177684710943082711659271834568778593857757044541906730269468811315650482927218516516825166985505708935138164821734713164515363372822397810214940661798734360706 (-58618849423333828281/15625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1116770206023928147270944776635110013440300880408617048990058514006605905165278812828110776814022529640978655667874609864505500107980184732738192620546468409326262658590283446605370618017311150598379933677652385999598635079418507771376450624884994 (-1873571467259470559139/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 511455539651851389658375778837643719882753908590275346983881760597197912146641001533125040243606526316773944067278884509687431834932317178730464248899694944332706858810193548200450448347323990527175676003185740059110055672541839660572018402885888 (-187956303035772744963/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1375465827969151241435423440768079498664007753149144024320093538570711581939837160142693713727714290273702915663687242715000922973624138293784262196547359410724233802378734404548700449412621135653118489206205713685912308432730282652337425677357186 (-468415713411385378983/125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 154297698413831829153382817886170338592748598874975296529632098448403547564839207558568913377876214027033805456429065543080434058333518503397568637214474139644750281572113426964498145512095623036314822982121058907836769189140496607343985850024192 (-117322119373483810749/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 442823490379415508089771495143464213020123963798248883777896719670808498433763179574289028496984455023905263318745922359707321127269481761466770053399599921934632434058806849467959846822345721642068018715323941183389779854381623529578823136960768 (-1879807731567474607569/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 842749116641191399155252754314205056048726704688666486195139733573330185603675714577519950124635760436391576332858629787895759671909839455497208893876318108026006309564998720736989237476625748959708705380562049585427171760781233356982234183483648 (-938584627112875986291/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 890502544800093846160533102395920846076513452723646231712335842441745211018741252120547519356929133568204350079535028156991911735611758880955583486040864942525187752429735714643015172981818582900150415133330184481882932075575500150460828837417216 (-1880895985575791222949/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 444518025594102533663043447447645940473307914906868539847044862239624776027230670243953366004687132783052747248797133955896058689969796979126738131064842263038963835613566635041262913318135542057941864343121919779548690555523241531812497318097026 (-1841940216676216292541/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 259327521219044089514166872757686014044276386801959963356214278602241690739970667162797075738310568169709045569994993766712204415607494561065461075145260174795813626202712037960271808165943826027990338036843663953972463924910927719950346280997120 (-187886472839478410499/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 590352476205078205486051232171282247514499250352537715652993234577109916168543821455550489334977142224071114490595935331569632379682166115102446012345392196473960998641890908055477101781963326321611012007945108653005581243513040605073999572513024 (-468717699789876655323/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 286539662072695370142710230515828061589975822589431125220387243735074560033242464063688936943467213644029591799048679020573970014046481939401534702031183521338288936825295915146301943509090946383865199194636321116880132773090696792264745566769408 (-1880278387767736201827/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 744087846698801059667305089072974427414593182492450260927321225858985788327723376774584883319586906436075282862351859021165427883802430611679110375065429355068999733542972522803867740327781310643504908720821803176686294519550706927980994888315136 (-752373016556368821/200000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 435750524304395073121911632666984294983948075907571071931263362027458765002424790858645692447411130403631546537002257957971223433293800784467994166869150348666565944419031041015310895312277056045519099657033369301533447292245128062727752429572226 (-919102346872061884989/250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 589310390574489982933693000550799238576563628832769499702682616578279502376964551018597479019833244508118159941587403273642759773247649626382433656830484049428116299272916411597901199554346131618685500886722952814843572009866877690046983034589314 (-375513934927014984693/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 733014801278130946074251888282638707686311294837916091436245264830954926652708146323157143838762079848603631126483164322132056025179559141281031586046444705082241160602415372881408715261030647124891157659476590671757276080164252300310389265309826 (-1877387781307060750269/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2646793288640936801915694804314776272151281500413229682471265402879797059555545992462050023141928970615990563964155362316127221913137712524513855577472691193226244639146017789501360825433319814522218116141913273734979830106567139352471954802626690 (-461708414326194633/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2902490778549845412639414178478457912121437463014812822841175620052757256513118275841486564348596077529022331515953972899796211349027702967193529760020945958272829952152797052446661468295861567801547722887845399142655642457172453963385401303171202 (-18457639742729001/5000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1147657542848145779336558015783525805733337602549893123742831626481980998897356869536424574965500727296428066912059053797793298296042157513934139507393443374129844184537675896790933964345579188909028302107767491529127244199652471326318218838159490 (-1862955406825898794647/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1663313383888572401232838116080695830638856801965419472028573180366494994603342761246587260687907456267726349375707447963575364616066335440289064925678039532872437787292786527379340570794538916038112630942561480088396748784263023415720514618425474 (-1864738398838226631333/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1422129660894631337904519742579210923439184518934775233176267167460032397338446614410288540726789500472712295498285471794507395051199629861360815678842780526794171329457315899156137265529596758377250664010807367268253602575287977591667179519897730 (-92954452593539466609/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2197039882652211812290852937453113359950302969345541057763741428930853880043700883982580362385270816746227244539642982847771107584895418077024958544766165478910513942723502412015691555987181490821722004262158037585044224610829898433395077345607958 (-469798845820041695139/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1597347394324307777593808237964198351587616029138625235171340606905368512314699519879258250383107146571026899265974292879375690907564087688607950527873250173112262127204618793560002656720069993864377229642560116037307105540170536570418510789054594 (-464651710896132791397/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2109126305910642668468144900706709539796653237303967989246439277761497813785610776844179884791801944418730760826608582729057428808566289272955391124900830814824724682387839366481747805513470136883232825895542040714295201006612630035935489779261570 (-1879197530141486523/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2193441525129212201350237811969643432869430564257585906792205496937310539928849091615191825019016499845043961138527370730733232301735570514311305387532453042068059254503781231665121393990848209975133219387461485817438393882951207748036659144196374 (-184567477275847143/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1034824163589678977844066487330636519578355906573108307990631473019071769172078494372619802953213023600201962469106658740864558293255879212313296488606529803304929773872385154259690165574679052667915129630097060264155632993473328745528262806008069 (-1848470003923203849531/500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3090592730773591203063710936318850266597612130051637598012455057714920767530515619270884194758446608442910711426305220131685542444362030739025967202957314108639289089654102930727372014154873267777942675856683311830789412007370505039901115401363586 (-1871834158713277094511/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393227505642971390899296600249338319008056767346496604201778464315993998472268728726061650039426669391074211705329592416879190639938544207755958062549809551747839084730825595742699901420111424808309566914786874336513836360791345847586403769073794 (-1827720215440389687/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2576015935959379265945522330406447883262576016816306318672853439923867028159369274018014899018916335123467721831134245837803973414185961878384865329224197884124400286403443670324735226109986033143004683782299945244665902403956882051462470577234050 (-1765444914844918857/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1873344690437657845772555062300166986455647768180790724269460978940314469609672193428893022675857275881937686907411841394969398289409869295175115712363200043990357589138263286553892753901147798277623426067092600693766045251741756812859966861459712 (-1863034706696448165117/500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2078092663472872143365656013255934194655588810258423974067619133925588787576332040262300374472295121822827303050044856524575363844668099116305727917176952299320993256551998015567659088533934878654207491186317416186350056399158006731124600147128448 (-1866448577111121742527/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1931819374162032703293260732398922948859792923498968547222775885264565320334004076816621731527996226853084677090082521299520990713356461601011319786567962921442806935885342104150261286776524210992095055205983937675956589983187448843184980671586434 (-93157923340094247321/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1722415017251226461471174718445799121307369003004791797079528555016021850195935625721087882607071552652302573213837661065693060800650100451192441554025375075289428052415672765152659352502415654509677786563219522057271943258333357500500921815601280 (-93880060556232630243/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2495414201700501924679149984488142111825024999035207858327185719948308686796346648781797210000029533282528896757713041567993585828556797082705032386422128210848623485544001171971956867094319116269797991622452559600028501049105847711641406601306368 (-939380666042712496539/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1521674755312554861902749382042420812311417715131143100039554892328308301152731627327377183666800211644204185173506911643497433834085836723067110907134240182691447649177338986256464459821378531294905794886786850771932245178061650244060939480445056 (-366436457177720871/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1283177304445534599187229096514911313687295418176676310994434096013559286566834269070946904001087155963021925720445514329702820791684421115800802070667793810536812887299004177861538273965220975928621098048983369191512935617763119944263207485497626 (-926739516721166244999/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 720183353567034515699725338481437147056697771323651341451307850220979263853013115538157769252256121038276043579298202828577002424831736708675562700286035803616805569203477572630873004347198125706210010985433750399994613180438149958334846155518080 (-470733227339185950849/125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2334860343651326780605956249053187793233488530468893791344195699874218152207745141107216754439301928525826844189391376012194779952562328493183561949427611535948672724819633040535978615005844837010263453747181133462945912460839147806353053627326592 (-931819732153042075911/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2058007353748331897899175133213823842981355355588780984917266466120306458892709812521671365052503736348026442351075626697794743068513376148857585772063930463862007928856722461046014618690170465795253879614398191020859961756215312705662346382823684 (-29307601454945622123/7812500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1470431481146776045736552387790925289885543984512338369295721726170212561524004004325032706849132469233382429569587936289161134331353482488026798930800903947218663476724699386637367970043901177570492448184724449448994387415255605310319532066988160 (-928612616841882357/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2183122173714908681900054815203634118406985870551583485462029183227143074100930130676954864421428599832867617818935186605835020135556659704357883319447559567804443751865511532113512044910641176696855545466981797555116024344956827909713457587798144 (-1880801023090129353/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1239942706317614373321343913725548873321954885401715248998789460512514254640259714494527014086250989520033313802782569116300013136012069188820599832584731723794025494214311084371923387929655777686001051648626766614187305906512652485120479569510661 (-114737501227513230609/31250000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤261) (j : Fin n) :
    Fin 261 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough261 : ∀ j : Fin 5,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet0 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet0 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256_packet0 offset
    rwa [atIndex] at valid
  by_cases h261 : j.val<261
  · let offset : Fin 5 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough261 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1085103545012867834906022801642553573855813129011397172365314141859760112182605473827369470946811016503873514253035440903544622056760754176227378079561431203232290716925989549067231920652895624245364174345489734064435482722224575599496603839136000 (-941502108657166121439/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1289393925557626579182446212731092165938839301829577087766820047109809404659120374855380445020339809452212146308243688572445311479959699305976240654191407653437491619449767644227292757132754398674240270436002247766122465279459166697689764904444034 (-464393546010506552259/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 938595338427926043291022548598116358166536968071308734288333972520749038118657685577486630257898582757229919095905067912908856589632272691454215939196393598654204070368517169201299623635822161888193344673537295648683099889284245646494140305670400 (-117268642846704591/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3098332941089732944160044423571195130987275290048542076616119596633258149440320922883947356336899358213523885313987919204298888591463490858968978014076544909039632490200194303622839645665476385503389610516773936842410626192627677991048450302533762 (-446069779367240079/125000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 304572108947576208063433231992345269642067493065277434245874163336970624560065088873672830716594195581742502522817675090694702487857745916955307522321672718095082100209912399955026416521960417567650401023653691091354105173012208267929481568485636 (-470333800969010566233/125000000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 261 35 4 :=
  .split 2 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 261 35 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 389217420927504075969000710447983233874046991067530109231429437659038756765381898216568800739554614971604426330157983291478473213669351883689442552333367637251293005261359981000697056592179580773140955852892439446711617972884544642412577543774465 (-29380689916561068129/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1207312022329307220577558230815870910904029123994888862118194272173225283770156366076577080064153576700898918213850115899406877008163571504442769987554225931944011589580026212332586625747077072529310566150840793251825712975669063122413053669073026 (-74837960231576466363/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 818631325188367612977079013727935596714823234428152389657020537123272806255440489712788926150427591272754277514004192186444471973713404916043886238917121469649101327910052151741890318552091371797323750611681198247734276277050566734674561976926466 (-1860513259954103561997/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 945576593257563572563834026386642460846771988317445173792795656299845995347920444952059490276113930029467825646564021146409726067312424032583109533971284130051161010820707337566802822598896112807622167176010196083029478683175772322939303391703296 (-117656171808455702949/31250000000000000000:ℚ) true))

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1754877412015898186838901042418617650184606181984832425035940335345701798290307869433590688575403680779457210135248629519013048245334362510135946925217452839457709601769759641013473099056745162998921034230269629420583361648922008162381017926545538 (-938552280374079306801/250000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 535592189082993704304721317139559632156207298113481697181298772793702334077282992523508233930865531957732636740107288121484094581809573761271111605621279905258948623089396908333663369197243967918155935438022546560373389518527918206221147431706881 (-376195449469320965523/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 693074775312544081832788083096795920816310636922113582168723427828841093731731199015590177684710943082711659271834568778593857757044541906730269468811315650482927218516516825166985505708935138164821734713164515363372822397810214940661798734360706 (-58618849423333828281/15625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1116770206023928147270944776635110013440300880408617048990058514006605905165278812828110776814022529640978655667874609864505500107980184732738192620546468409326262658590283446605370618017311150598379933677652385999598635079418507771376450624884994 (-1873571467259470559139/500000000000000000000:ℚ) true))

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 511455539651851389658375778837643719882753908590275346983881760597197912146641001533125040243606526316773944067278884509687431834932317178730464248899694944332706858810193548200450448347323990527175676003185740059110055672541839660572018402885888 (-187956303035772744963/50000000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 261 35 4 :=
  .split 2 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 261 35 4 :=
  .split 1 false packedTree3_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 1375465827969151241435423440768079498664007753149144024320093538570711581939837160142693713727714290273702915663687242715000922973624138293784262196547359410724233802378734404548700449412621135653118489206205713685912308432730282652337425677357186 (-468415713411385378983/125000000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 true packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 261 35 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 154297698413831829153382817886170338592748598874975296529632098448403547564839207558568913377876214027033805456429065543080434058333518503397568637214474139644750281572113426964498145512095623036314822982121058907836769189140496607343985850024192 (-117322119373483810749/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 442823490379415508089771495143464213020123963798248883777896719670808498433763179574289028496984455023905263318745922359707321127269481761466770053399599921934632434058806849467959846822345721642068018715323941183389779854381623529578823136960768 (-1879807731567474607569/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 842749116641191399155252754314205056048726704688666486195139733573330185603675714577519950124635760436391576332858629787895759671909839455497208893876318108026006309564998720736989237476625748959708705380562049585427171760781233356982234183483648 (-938584627112875986291/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 890502544800093846160533102395920846076513452723646231712335842441745211018741252120547519356929133568204350079535028156991911735611758880955583486040864942525187752429735714643015172981818582900150415133330184481882932075575500150460828837417216 (-1880895985575791222949/500000000000000000000:ℚ) true)))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 444518025594102533663043447447645940473307914906868539847044862239624776027230670243953366004687132783052747248797133955896058689969796979126738131064842263038963835613566635041262913318135542057941864343121919779548690555523241531812497318097026 (-1841940216676216292541/500000000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 261 35 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 259327521219044089514166872757686014044276386801959963356214278602241690739970667162797075738310568169709045569994993766712204415607494561065461075145260174795813626202712037960271808165943826027990338036843663953972463924910927719950346280997120 (-187886472839478410499/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 590352476205078205486051232171282247514499250352537715652993234577109916168543821455550489334977142224071114490595935331569632379682166115102446012345392196473960998641890908055477101781963326321611012007945108653005581243513040605073999572513024 (-468717699789876655323/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 286539662072695370142710230515828061589975822589431125220387243735074560033242464063688936943467213644029591799048679020573970014046481939401534702031183521338288936825295915146301943509090946383865199194636321116880132773090696792264745566769408 (-1880278387767736201827/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 744087846698801059667305089072974427414593182492450260927321225858985788327723376774584883319586906436075282862351859021165427883802430611679110375065429355068999733542972522803867740327781310643504908720821803176686294519550706927980994888315136 (-752373016556368821/200000000000000000:ℚ) true)))

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 435750524304395073121911632666984294983948075907571071931263362027458765002424790858645692447411130403631546537002257957971223433293800784467994166869150348666565944419031041015310895312277056045519099657033369301533447292245128062727752429572226 (-919102346872061884989/250000000000000000000:ℚ) true)

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 true packedTree13_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 261 35 4 :=
  .split 2 true packedTree12_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 261 35 4 :=
  .split 2 false packedTree9_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 261 35 4 :=
  .split 1 false packedTree2_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 589310390574489982933693000550799238576563628832769499702682616578279502376964551018597479019833244508118159941587403273642759773247649626382433656830484049428116299272916411597901199554346131618685500886722952814843572009866877690046983034589314 (-375513934927014984693/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 733014801278130946074251888282638707686311294837916091436245264830954926652708146323157143838762079848603631126483164322132056025179559141281031586046444705082241160602415372881408715261030647124891157659476590671757276080164252300310389265309826 (-1877387781307060750269/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2646793288640936801915694804314776272151281500413229682471265402879797059555545992462050023141928970615990563964155362316127221913137712524513855577472691193226244639146017789501360825433319814522218116141913273734979830106567139352471954802626690 (-461708414326194633/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2902490778549845412639414178478457912121437463014812822841175620052757256513118275841486564348596077529022331515953972899796211349027702967193529760020945958272829952152797052446661468295861567801547722887845399142655642457172453963385401303171202 (-18457639742729001/5000000000000000:ℚ) true))

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1147657542848145779336558015783525805733337602549893123742831626481980998897356869536424574965500727296428066912059053797793298296042157513934139507393443374129844184537675896790933964345579188909028302107767491529127244199652471326318218838159490 (-1862955406825898794647/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1663313383888572401232838116080695830638856801965419472028573180366494994603342761246587260687907456267726349375707447963575364616066335440289064925678039532872437787292786527379340570794538916038112630942561480088396748784263023415720514618425474 (-1864738398838226631333/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1422129660894631337904519742579210923439184518934775233176267167460032397338446614410288540726789500472712295498285471794507395051199629861360815678842780526794171329457315899156137265529596758377250664010807367268253602575287977591667179519897730 (-92954452593539466609/25000000000000000000:ℚ) true))

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 261 35 4 :=
  .split 2 false packedTree19_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 2197039882652211812290852937453113359950302969345541057763741428930853880043700883982580362385270816746227244539642982847771107584895418077024958544766165478910513942723502412015691555987181490821722004262158037585044224610829898433395077345607958 (-469798845820041695139/125000000000000000000:ℚ) true)

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 true packedTree21_packet0 packedTree22_packet0

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet0,packedTree22OK_packet0⟩

private def packedTree24_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 1597347394324307777593808237964198351587616029138625235171340606905368512314699519879258250383107146571026899265974292879375690907564087688607950527873250173112262127204618793560002656720069993864377229642560116037307105540170536570418510789054594 (-464651710896132791397/125000000000000000000:ℚ) true)

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25_packet0 : ClippedChartTree 261 35 4 :=
  .split 2 true packedTree23_packet0 packedTree24_packet0

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet0,packedTree24OK_packet0⟩

private def packedTree26_packet0 : ClippedChartTree 261 35 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2109126305910642668468144900706709539796653237303967989246439277761497813785610776844179884791801944418730760826608582729057428808566289272955391124900830814824724682387839366481747805513470136883232825895542040714295201006612630035935489779261570 (-1879197530141486523/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2193441525129212201350237811969643432869430564257585906792205496937310539928849091615191825019016499845043961138527370730733232301735570514311305387532453042068059254503781231665121393990848209975133219387461485817438393882951207748036659144196374 (-184567477275847143/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1034824163589678977844066487330636519578355906573108307990631473019071769172078494372619802953213023600201962469106658740864558293255879212313296488606529803304929773872385154259690165574679052667915129630097060264155632993473328745528262806008069 (-1848470003923203849531/500000000000000000000:ℚ) true))

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree27_packet0 : ClippedChartTree 261 35 4 :=
  .split 1 false packedTree25_packet0 packedTree26_packet0

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet0,packedTree26OK_packet0⟩

private def packedTree28_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 false packedTree18_packet0 packedTree27_packet0

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree27OK_packet0⟩

private def packedTree29_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3090592730773591203063710936318850266597612130051637598012455057714920767530515619270884194758446608442910711426305220131685542444362030739025967202957314108639289089654102930727372014154873267777942675856683311830789412007370505039901115401363586 (-1871834158713277094511/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393227505642971390899296600249338319008056767346496604201778464315993998472268728726061650039426669391074211705329592416879190639938544207755958062549809551747839084730825595742699901420111424808309566914786874336513836360791345847586403769073794 (-1827720215440389687/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2576015935959379265945522330406447883262576016816306318672853439923867028159369274018014899018916335123467721831134245837803973414185961878384865329224197884124400286403443670324735226109986033143004683782299945244665902403956882051462470577234050 (-1765444914844918857/500000000000000000:ℚ) true))

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree30_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 1873344690437657845772555062300166986455647768180790724269460978940314469609672193428893022675857275881937686907411841394969398289409869295175115712363200043990357589138263286553892753901147798277623426067092600693766045251741756812859966861459712 (-1863034706696448165117/500000000000000000000:ℚ) true)

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree31_packet0 : ClippedChartTree 261 35 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2078092663472872143365656013255934194655588810258423974067619133925588787576332040262300374472295121822827303050044856524575363844668099116305727917176952299320993256551998015567659088533934878654207491186317416186350056399158006731124600147128448 (-1866448577111121742527/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1931819374162032703293260732398922948859792923498968547222775885264565320334004076816621731527996226853084677090082521299520990713356461601011319786567962921442806935885342104150261286776524210992095055205983937675956589983187448843184980671586434 (-93157923340094247321/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1722415017251226461471174718445799121307369003004791797079528555016021850195935625721087882607071552652302573213837661065693060800650100451192441554025375075289428052415672765152659352502415654509677786563219522057271943258333357500500921815601280 (-93880060556232630243/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2495414201700501924679149984488142111825024999035207858327185719948308686796346648781797210000029533282528896757713041567993585828556797082705032386422128210848623485544001171971956867094319116269797991622452559600028501049105847711641406601306368 (-939380666042712496539/250000000000000000000:ℚ) true))

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree32_packet0 : ClippedChartTree 261 35 4 :=
  .split 1 false packedTree30_packet0 packedTree31_packet0

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet0,packedTree31OK_packet0⟩

private def packedTree33_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 1521674755312554861902749382042420812311417715131143100039554892328308301152731627327377183666800211644204185173506911643497433834085836723067110907134240182691447649177338986256464459821378531294905794886786850771932245178061650244060939480445056 (-366436457177720871/100000000000000000:ℚ) true)

private theorem packedTree33OK_packet0 : packedTree33_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree34_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 false packedTree32_packet0 packedTree33_packet0

private theorem packedTree34OK_packet0 : packedTree34_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet0,packedTree33OK_packet0⟩

private def packedTree35_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 1283177304445534599187229096514911313687295418176676310994434096013559286566834269070946904001087155963021925720445514329702820791684421115800802070667793810536812887299004177861538273965220975928621098048983369191512935617763119944263207485497626 (-926739516721166244999/250000000000000000000:ℚ) true)

private theorem packedTree35OK_packet0 : packedTree35_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree36_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 true packedTree34_packet0 packedTree35_packet0

private theorem packedTree36OK_packet0 : packedTree36_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet0,packedTree35OK_packet0⟩

private def packedTree37_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 720183353567034515699725338481437147056697771323651341451307850220979263853013115538157769252256121038276043579298202828577002424831736708675562700286035803616805569203477572630873004347198125706210010985433750399994613180438149958334846155518080 (-470733227339185950849/125000000000000000000:ℚ) true)

private theorem packedTree37OK_packet0 : packedTree37_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree38_packet0 : ClippedChartTree 261 35 4 :=
  .split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2334860343651326780605956249053187793233488530468893791344195699874218152207745141107216754439301928525826844189391376012194779952562328493183561949427611535948672724819633040535978615005844837010263453747181133462945912460839147806353053627326592 (-931819732153042075911/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2058007353748331897899175133213823842981355355588780984917266466120306458892709812521671365052503736348026442351075626697794743068513376148857585772063930463862007928856722461046014618690170465795253879614398191020859961756215312705662346382823684 (-29307601454945622123/7812500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1470431481146776045736552387790925289885543984512338369295721726170212561524004004325032706849132469233382429569587936289161134331353482488026798930800903947218663476724699386637367970043901177570492448184724449448994387415255605310319532066988160 (-928612616841882357/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2183122173714908681900054815203634118406985870551583485462029183227143074100930130676954864421428599832867617818935186605835020135556659704357883319447559567804443751865511532113512044910641176696855545466981797555116024344956827909713457587798144 (-1880801023090129353/500000000000000000:ℚ) true))

private theorem packedTree38OK_packet0 : packedTree38_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree39_packet0 : ClippedChartTree 261 35 4 :=
  .split 1 false packedTree37_packet0 packedTree38_packet0

private theorem packedTree39OK_packet0 : packedTree39_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK_packet0,packedTree38OK_packet0⟩

private def packedTree40_packet0 : ClippedChartTree 261 35 4 :=
  .leaf (decodeClippedLeaf 16 1239942706317614373321343913725548873321954885401715248998789460512514254640259714494527014086250989520033313802782569116300013136012069188820599832584731723794025494214311084371923387929655777686001051648626766614187305906512652485120479569510661 (-114737501227513230609/31250000000000000000:ℚ) true)

private theorem packedTree40OK_packet0 : packedTree40_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree41_packet0 : ClippedChartTree 261 35 4 :=
  .split 0 false packedTree39_packet0 packedTree40_packet0

private theorem packedTree41OK_packet0 : packedTree41_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK_packet0,packedTree40OK_packet0⟩

private def packedTree42_packet0 : ClippedChartTree 261 35 4 :=
  .split 2 true packedTree36_packet0 packedTree41_packet0

private theorem packedTree42OK_packet0 : packedTree42_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK_packet0,packedTree41OK_packet0⟩

private def packedTree43_packet0 : ClippedChartTree 261 35 4 :=
  .split 2 false packedTree29_packet0 packedTree42_packet0

private theorem packedTree43OK_packet0 : packedTree43_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet0,packedTree42OK_packet0⟩

private def packedTree44_packet0 : ClippedChartTree 261 35 4 :=
  .split 1 true packedTree28_packet0 packedTree43_packet0

private theorem packedTree44OK_packet0 : packedTree44_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet0,packedTree43OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree44_packet0 from rfl]
  exact packedTree44OK_packet0

private theorem numeric310Collision46S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Collision46S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision46S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000

private theorem exclude_collision310_46 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 46).1 (representativePattern 46).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 46 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,false],![true,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision46S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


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

private def supportWords_packet1 : Array ℕ := #[374139738069460155371106937608040999642555529795925976240105912201904574477596596806390475932247531116615465602768387361493174313263968768712392678464576302223690892791553426720747009848352287359673972705661743410283525507558371997386208613906892961532905369333554470982808662940748046281056659472241575902007776850434277646599679616271500910371191561042493461031569084914243285474942997535367964483122522438166049,
  178345186153395913067939664096776371153624916010205729889936901677641174587521222500691894519675847274401739238761041853967135970709633178992113451666392022183678164446787781334141242243685896376707094374996140471416277119013446428306056945516765170046902051891196262327299591613216739772487615401299498474731353963097626859942721229057156051712234888868932804865556747949583008377838323740495833728951612360641201,
  337084306529736354610112662028719204390179185469883864811195581483494095126239438488831601791928038045557068773441427551137427826077146788778107672356095963609854112417539126300121648407796224651615837538279228068509382326531894709365175285162386004372862953914708262548835506668561901951077055866392337635228245585150483540350094312719802668377136755504776098569998836771140392094192533255835239506344753502465498,
  644406185019047881907288096421637173121429358410553520827939882517415349993513294853270569307367347741887838325444125293994302246684325487771784151546575297831863714708236495499521267787874723668132235104458101626650481045618013188603192497576608924897812609750708773319682863065431967784145333437095049404593547686260701460049617517719167857164202792271320639669608873373398752679571468750564112833982511407671250,
  660432210753369606841575949493077051079904431340180726350256400297144767379734926040383231831004337563733655909651071795955327514687239205174622957330025726368103870896468966444724882376679605934452581257618584012221339844435224131931086176085707325879801314314505736062067821824171080151775080543831988638419688609603195371730339383824272624729145667081599081227882612010977188141805830587770817374442964460965604,
  354225823562453598685169104707963652604992208421201444049236066416207260974073917013610382068364587864212784434481163456087630165890173928979351237293407321020817137304039774230067965202640247162456302303540648483257010174848274329134980053812529368305802471899645301447903738975673959437483704980237869342513318286342254449699741019451559468402566051806242215414637775547766060254232360548212940857584212627141440,
  656873770280846039679498962295628630225914049147636221828098977313465184326240619105504098001689825677100277751796427858042486908012023739417293925367679053650844467048369766620828529530780950066321948205398453613197739357218929328893343451194238385345687741736401094367208712043121337010122062559835214126546949395676029228007277587929055063628448654502340759303504625154836422840228913733283430021899372529599089,
  574410182855463752448536415110272735799824663243997776564155465260387854824376662981410673807719137668316511539380917632972633721163194767444310340539241428291765763469275654303864070593777719279500628319675907424177507620777838672581626152703945807022390089643173120895030573224071527067580469711121263699572492257259007300054888072274293463585472220011718488634315081272304756774190403999561326663979661086137693,
  644057938608370769281390435564321430345328060989490580757792605036883419257449966244067516974168896407782502269716465967642205071998459247690203352670752203910021469985061878139875387219325561862785555915010319687922408376908248811199464156715090175317261479458587929102341528945582990508414184907487613887934275357529160758969765593355002514562022415294814861762357320200914411159048018295719907326803824230492095,
  189042931209814543000109701091896066109320481070722483014278148277441854394674216486389810291877319487986616846192677861834254041003376159190554050183585911337527800630714322693817983648057744756218523600404292110192113494187848381568218807645957419512169907757148781694025546098929533059553528658454516872351532158997217093085724562788658491878209372789471195590529199926039633576511435623253385358318016209342741,
  625358701992750137311388085360851083140508296809930184526000849372967667762875915141731017940407488326108397664865075905134160602742415739226912144428492970585053257498267966005460643245387861763837540026524418380489809760615184524561761555565039524554033095080669061457215869317495270917229302854070207308548190950038536007297454524444007511855455170173536674827610976767281571905779422529220724844588831823283182,
  520403416079430506256545843032357860809673080592113886205490367222590716185713039145344337582748486554530775828691378282387819001719303235362131199417588825794765505226008396479903303663036353505153895892414956862636104125119785454838367867782272964131817001983812349260980996445835645284995642274269769966637215320485839707707767202092456186916616648848867747591060650496701612357775797249442159643037859474333966,
  614371690188185314797885940432414792990367062115026334502095587749659174519677297957939876346198502031911693773397357676532535486807564142424026705099756069263230898545583686557267845203833446041779614458099013530961056481173589967101100160446681547813834140463347255944847460515866261337856221916298618070990592117833897989349304369160616715494566585623279638119958426403921693351645193629271467522946758574484919,
  227762411455464617036323103571570698997524333393678342095023482123256074987130154810778544209057427916524511434050562678536073358232236878513977724759961357171456298473493863344892639353646461494987347277969854489771110222134726486499774134656209494457027716587551971902749549239963275226253600035461152184608347545688152981317364462466484952582702078248655749505328185456561975416494083457427078560981357184322982,
  430228440531903340699269077341057452628270616436967315622725028137993186440090248094109422001801943528248981990241065246002479552421983691414178028657429324485580281633043918490536397297981015409834962093048363655582624536914589612865926577020319727294227062880643972028733031493286653393972837304326105073035721135971361102134839359692759924438040716046789996065442405949380731715439350466477581722310172500313969,
  627517084862578636524890341826733730648927425825124581528877977716675918590694947455277031639673224193293767774807816258045598650206778402996580333541337770252102653331960535984811991584347638909926859316323508529172687790044276048396218861108317733895186538583022544362364715452386636672569133270600332368507801117407273122810367404601632670430057633368324948308770256802706566969705847759013637456252712254165155,
  443138996667549801664659947747108355617291904938007423387191688358425381038491593810428150557814414335289570329235857024171333002317269513203554800723954680812954771494451069035750005535622283628649065031044948181515562596302712602464434075642661674810049668230463703986740407700102058034527239236925113097196424400713452429424652686594982966209709056645618875847944790618314078540661731874512964970148850009441047,
  603687620136624364316419715869751267519140790705645200244190936887067576643841756367182010875441049824543968067765631786026958314453438243123900566244258742904700256965389426125697225201735894708149557208986222973054653296496329589495236108539453901375032996671321591246508968645149277100804659554599786024620774912216017234260111611773142900793465379697334769927892684146171352095181459120542210300904712990854509,
  776165573872559975351726932522488801044162248834388356126017782106175530696895956882685092866953411188500061297595627817605895290814434399440780746183306053323013038686371557064392888809295181518494174587088170490216454557253236213905049303570516247797988776899833503502426949222199710320948892467452552821157973874970240436361735564873277648391878314417063437762588853227469979299693489020380021521830467729811368,
  613774620361910533893227377978016215657397981976991943245838812363218153560241900240787545650214842812288933258270611481450380137207931887222381268888376716056573090971290697053583487696442526726636987193917612918449528038788953418757711462796072635535433426250659780912002732804792465652120151175301902162134137900352014267941867805283784825997095985271623733199112643337080193457741812577509144095563051576194048,
  519762327299044911681845571764127102111027173077542049945457315725018416552623545837783744524067782220733342231739412806540400522380020759028522020573787519489492876657555933536362217769919452616123507007702117574489298964085807180085214836464933713190924132363339053731242566821135303157289160735302900335479779729230300578704757136104059506781181775655927399441358490983664001262480272241015106485482437799457927,
  870390884978891175881563187519811861055827618621235941675497039932617079201789053786582588314384928809599290263281033934381696944162585947973331225087851027045941999414183772430437367923745558081259719767376358360558015709867342018288162400805098030590751574717550511077464596737916188451234796166960551106356900001602126501086511679606360299976419672872908930364056301310105115717935554011872746809423544105632112,
  616499365905859544604761125428694223633934557124959170397655394277357636489822714431808899162469959912444015690769369300787098767501635418197563322936397929365086820156192698417474251158819697902530547781361084297255087075963019624896807612941955909729069195507183452103142683750002707315392546405841905608272779457622626677896239507084450259959008636466037861465406781531736830477267668090309818517607664256482586,
  482430918516270286098508178759987512769005201502619699787411550743288018698957680933935978756830435856565974870637003528498900748440785405357369618172662818521443228931064615061656098862097555327978649805317881792831441454509619880699197085905526733475411204962262043128471406969086022920431683579490614795154299238545652118406163382035717364339106882997409068028163933173426660195796992809453828753217552317361751,
  449451885924268124236633991249871568767309902899518728344908933686759801330314855253642166499287539894594592991551171915856096384313907251081941783063342867789331529331258902753808164222503128182633009441391935171235642940125256207031276638657607203769374222975843221195904337280426235537200560869408989165149077058788927619788945451016065984997081002251362575363110424702657777572165232041109711428409083394501028,
  388369985320394546545495568994191317237442136207770857195612914575013453591520511261140118212150445178351033743315835272896631996696276471290090059439924192515280963061059172075149483552898033038190476202615]

private def model_packet1 : ClippedChartReplay 64 408 45 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(-1336967437679/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(666193749561/1000000000000:ℚ),(577166326259/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1801924073631/2500000000000:ℚ),(516526459713/1250000000000:ℚ),(607896933567/2500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(822149302917/1250000000000:ℚ),(633786175317/1250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1839112979718311694393986692191569915469525572296844753943656252558131095550483627909119383687996625972378257284649616520125570045940046084291681282497174173336320755232029585150224620975937344466955939719686353976488668453031918755924234375610624 (-937333721129651934867/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1018680770413019590042651679927784755806568039771507507537294566646565035664042342128579835909666019720372079402389037300843796765419796550346754876252655097239335891567651976227140397978433325325764668770782923761479221962383126683284573973422336 (-15051880455468111321/4000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3129788543815833589328262943530182792840095142900364088738702718207350313836545394441392386993756767317475847036499090855921099091359424531685720179235565489243792107655313448214447276308488193417921909189207944100697930950946030741079351405727874 (-1802393907631364559/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 167319757568755496954343316906046839659621956234162882366459728941729978340763760131355831232372508440734637929670083424123184989765784676686829459798061676354546679130029185685998918934858189334485934969021824874426154202533687229260534116155653 (-376411655618066607459/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 958444741094971730172780893933654151842153476025337155349760356965502586759093573485415163253151149149641836180228146291763403063843500078214888653176401706173147410855397499632891203236344446138903814362647510092256971972267770639075962139869447 (-1857552169461849054759/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 687139669434790236079950477059010049044357273554368502541389356660330900692787172307252366025647426052538908180294711501578677037160739791111554692381966481037930768382973126489182876003411079637544620131089920934927386103285727819471910815142018 (-74829004673150563431/20000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 534793564119999463223327959140977450709347261356557633260307979474955344856532518482442680984732148625901550559345561973043343104813875480780759366102319603489278943121870902863027845361457408323578013182641918677906298277868941351356399494267136 (-58287027326392714467/15625000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 411453790433001344320028883029721391686447230919200796264622303806924934168823849527194276835881095771716468117384303869112452922351594638562546914663137523522211510023473020296274020526652459493262187980266625260929576325901189912283449081917568 (-375309781310571911637/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 676735639446575700034964113792521700526948046259825059052261772442481828840571763976566336589992970968568401587517991284214460362407436630990692656976153949295230412923124462058404866952044208535200624734490448273592528218301452468709781832765706 (-1860404497721795130501/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1086941442537861616998798517930859454359184655639916534399450254197846176375950113083048563914779993842615100281553701921519570998369199838081162740350701961545633391738805841906584953216741300607324789457997088879570252194759274783539839304749186 (-7162176896824572981/1953125000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 605551173227573115233151733572594940842741067797691047512734587825153340875512610174556590305849819706612868328239753049811635548585063122967146662391063347326123754403870538829189116983072913218390384262256603790763948754240818650570759808708865 (-1863663862231989290973/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 777821383808602633379438471359871047079115105085342575197114533658419722165677526321795152243976919236007313169007776831980766946979922473347589622896675986343165942758864645658587012863052279668757479187988772664073134055549619119912430780252419 (-938363567885948833191/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 535095343866950331905324200083664694196886739408927465643268744370551809717859788541955006631920607572314699566238321596793331133488481847976215473753652843737474177467041564761456374867736936480262310354372424324083028529083338740114403235258624 (-940943650929393549459/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 293360155241864748199097265285302394061818429911925444432302723904447987949475161509254511606883314008115625867142196837551294766072796944793982302703459248257579366073596368564263706881071272169899770778203980813388660190445113731613016809410816 (-1879368174370364391543/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1182856506364229689561843187732228885366728286073528765368747524582416580773912945114200309209786851747933971931116077921416393165322968219011806868832622354763828299066473466628427012954730381694306393456557582770421520345048227700055529728069888 (-1869874847449507204359/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1220381981791035678493259232342487166529014765687425237509290214935983400523946259615882432058036511066217145797092082673157264563783288910917507389356657366240938326663565794636228186993838912295333337357070481350436554847385064970156076562624642 (-187687389199616141223/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 617310190633024928103899041934058083311854206470167684366415985593180344752342230445609422569374280481745150571731426586380073483380620607086025375620241830481357656682235684555037543295923163197154359200216989792009497471062286993269371628822784 (-1881291856167997558749/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1431239653285033514961480967408634608513546555694157297066753569143289434731331615698688203252548067998125837435104101687239405042690456168979302834629297052963095212337473043144508705821136633605893653332859311909214971527453660655490823232139394 (-933393988246015262193/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1659205470247016198884317468641352822648686834821527200838935012253385611148881589239808495501030625820174496453201955881904007214945481731623757357411598508504419880317611041372503364571534486312473269635732936372432813971745907411260903014801537 (-376208002948984069329/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1118854585660556003568955808965506445037685634624894265815972463267200427695185481000460664826334606274299870186320586301078946915904679057833779389827556816247227811831002283095591505466604004526305999675200964945536731391612503740596853397160193 (-935496575229942502359/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1918513898346780164689295512285100220188458976321884500290673336674312620758624117200304186510746546276256040657262880156658655220470127071932017028644261485818081020931733936627893815956137200154156885207629721661418560518446474640145246845554817 (-935150868322804010781/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 513740819270201255157798819008607743916037177742967704678358118248140244826239649715385370215353667359087529563664128081961832471036224058363797989673447137340825277856045258218275677185868621362306784926348518507950273243965380179338978098893059 (-235217249338199349087/62500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 928247830280802649778728700173346538991229468237656266155154292513017227401028871603633055340652873418234917353925024240168088620392321090634784024718529389996366736319409695124395789012708331090035917023234316081986781754952149258808641261932803 (-1882639925559098886609/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 799018793315276828075045078467232315911919805167047863852480501407220680744211536901330667611467484939742186516069047276184447035800604161346527309964056162283586679823682403907590655815520449857955040948708708044633009361805454151346465767833866 (-187711928960182328397/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1180843521366509841833283687047223392943589773531019054149323582897360907250442755648240430069992023436997019621140323404177726524223633846943312983522251879422141491835016666119447823822860136221882486911714705433129024395976867479980975517679875 (-1882026393348134201847/500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 542430003461529689944957205127618953535140273756360010773691541326986260950057491328156560796163667783104431550710779701783897465991395587146111674085616090610058760575674805327590516518667870223674004755769800019443619225827032878572404227252480 (-376606342699060932663/100000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 988609666277408689930141454036215663520407554208850839016229834409602333374199420500268200117804966459828591163314015513245847798317738748359291134568252555883507146680520183469352129347510297943840140411747178318267876265421871933058315222741122 (-1879401891573446176371/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 770494277824122810388096146352124621814183314988845642089506805015750806105949384629642038233355604889550720037600483874251889711059418165795123265748646866181065770670646470054355268196418034026265015868084204673955845154834603372258709478363266 (-18794390137367882847/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1241452646929622316943147036405574894729237848470055465754416700702129688927422619904787145486412757884429106289155043724314808359281942046048111096050886351156071096354137906473387539732721148426365058484414276149042050529941943811219451495977221 (-941344580063592788217/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 759971395688028624877345686415122922565455068563696547794450002502213125924247650665428277061642303688656494114537535616429094215981667462037230063185633404721608375822690903826686008305730836345632386279828817520953736330510306627925066916331783 (-1880588837338658004843/500000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 1597867942247905597364242790807180564141774399811867158731357390964995008260159432915377146078736422299180199494466121492239838843120938214939570147515162545180002424255464233643137656571344760555749155738794180208505381678639443755737192252235906 (-470728205112240006723/125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 792738070705063401443694783322424679341644728987424885194950047910826941719614321182944232269782351725505159177815811026396440596366109416869174641890961411634392875297012104381271197369106893290639172895987178090388405672834952520544383678607617 (-74862830100324535581/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 299853446859058105964398513631628189953463022010700261006265759788103255059133297468726091120825879086815548836559135217286793572643361605577898029963589256469296033214357480489018949693620683912142948567211598700682286163063503831593723067961610 (-468146795378213751753/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1275105256223631982285163698886441427557349243103768184669298598226578796716435820015686436945120100061897656491714806160367167966299696509486648140535357742054557634734663463797722637429414612933629431727609523872453565035153349771898387879817473 (-936046463861698961577/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1025024135893199279759614841144574451799675052170282305407066410815591676234858845120741850533832823499098901050767620039445152501392226628086145793497790481110586154537532491510563585882095370800016626391328909790151560359166657977886471496315146 (-940153301786584859331/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1072334453655491505987046640664278543934933615553023833243591278293695100210574473983594289871234740765946058327844830933577358565808055218143065095652420113168388875432815678654927985223292120203047450444423189485795962873927713372055575720276224 (-1881168981215673908073/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 595795920206132864219332407589530073429015475837605064633158032433511394893333464817871036925216541249141388369503099097210357939115054770701552627385630756051538316152974042808066752350973013580344710666429102992767812371656118500159553010008320 (-469171778153679797967/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 845912255987788881493368159420423817490432702257456091231315764477820824373955115850449623823655453965035879707731374452206952613975761233694601887259051640571522502757458963949902973151300810771180458309244951749994719407200309875897183860457729 (-939470021062822663491/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 388038276344002547477037052894553292922495236660882399149241881263142408098665691224838044072721419591986287507525908668610736103576952094655935414692283457914499636131671162905764295521920461976465842063453662880661472499087396198281947449405706 (-468885594727676474031/125000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 674061114485706433565600823857355632213150433930206133509667041603938976047735205248347795035487826399864834097184913261654907617064205851220932196507130967232709093356337792623304763025451950790359570841717582298463014235781815241972851467886848 (-470217136572000564333/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1299060957622488273449237425097592619450397253646946049003455495613978960473430074806460421028392183014233964528204131478114903077852922093115670399446879762998702717745817063665644873836051768655823220100432851760553809298848771039641620856316161 (-938520387276767586231/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1131750056728981180289254101444469786475807368014349796754696461127209433965181042611693046451452341622822058993196572798846699451461242663151256036675201223026292512230274611974694002333382887094195220666873540455316774086894231584367237231149322 (-376516339488882152613/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 972255918082937512895520685139676140141243646509664663565561560944687854557208119411638386501501885402767386623426630361561069858037336045403460003564228847735335440097090416970003855010621028434204864344526970064868204007613163067703177714020608 (-467066261626613812413/125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1097863415756536812035373971222840638209443639877925689887148441999211327601180119346271681666138000667104650793119220228710645126306738092016598502010771377957441588795835335660325498328024565265592444948241933543673907741137986313082586439254146 (-188175509141113010901/50000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1585501171792600291878375550133308072071229176957859061488064110325104569999174149435789468096985575071296664213669681724471597732760362513012299274251767705189183658561844445630376369978339147591310599235881783480725738808986129946545587914948738 (-187822607157416253627/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2211680836733099561095811946211727265078961561004739710177601645129402517646164614631106415773389505964678327805166049343927752150509117627304832280355516599903157683990779498627471732701743461653489299425356051237243316287581347144523189206163586 (-932927387428751277777/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3164136163379813610121354679381835264000132245919902005057041584718476635062193638167128332746929680252256918952131810124353892870933948520014998070979474236969422682698349181330642558353801888171113192514627136364060318800089180770419676440400002 (-455543522638425207/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1429750888828236290400694198455521580208105399682330137563334743958897353941984002321194353415708197416785595970049063521307262809920366411432024872680714988245863958401523634117771033326279925341896366126186803504177115477923134053454545664630914 (-1877969635666682981859/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2600512788404553612272768999660107656007236400665385708639885964600690364775562906811333818048880289864088431350124266971620512931934825224862076251444071963791546151401749094657600064237569794780613188321970024195733303067612936925922279586431241 (-89689756604870802201/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1788712297735693076820897437933154175024711643459043502068913842934746395715999609042756536179219064190843766442190971452469131426271239067704143922948301555625658970907576355801275260361127127594890291909770256650975926438740954324650779475214625 (-46510869505489778979/12500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1479316766660176133750694076563460386749153398075626882178671721020346479229455029369617099567649361758771553180428404301076671743027383239279257349246568180921924739986897052027511256226724364837077450580067759945641901031329397358139518341775622 (-376597035059628897789/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2320408490292246209172093182434454804787274467800697811269963543147575260020478570380849897897680499878906103616467998115270957942811200749252757853310385015517364341474880802430304298964042287047598092332597801235088443906822912702288884060422274 (-466290415144565253183/125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 681182736228542289489799682320576181294926472310908372860431834781497586851481087070540142816191835750214211314365249194479977659942358805312481852319678487801347012289653528917326396120069878230462682317003893392916554429307417417690452759011456 (-1867435323671147963091/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 681695886823628711718539185941875140716946961832815075527104230448976011358690105135907271709614738528970101151039761044293809100990995637323156807034474050130676466102672200766008675125383418420604080798920160876783383784030419361119855497318668 (-1874503658681423052351/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 613365747532800118567598488511421344239633847552417733322686209408486862406824963121794882687769090559044446673568618870071416603176326552761805977633947710824117401755785491839938341004048526424385832983491975320007682259575691648258457561964672 (-188001121146673730979/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1211129095935091096651646098125680589758980933261807322864527697167921395779315822771971451854177676878526311871007872018124445356949493860204558499003366446394567885380579445013744879353316581199802987191696282112249937115776233002793415078740260 (-1879121689560080058531/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1283925502549380262164209159053112468613820173780542450412300700485912348996385555492353379475979123971541949351804521278256214019775552328238860507577318478837679186911297798475127259499690142474273151225786760426127117196619608031894367935336576 (-1854803289361465613559/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 379718938555592200126794068742486343351837157657360671421552919285157224231364745282678628389158483015773074267716887704809317353795334210380164897458243113554357972887577147616954389576899640299010632378153262063014752088280700562854241565483270 (-1882427791676780328831/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1092294243217718752910162127083831971524574221449451399906776420146952514679280601528454953672105630129106416219685233238421992210402324381106201528720979212055474871735564856152602750860493122203568855296816075127849617525830974041554643108921606 (-57852341242187083347/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 363318097509188490506331331272002844429088664400186307799360846513163740663469816433301846076164304679183675427057325306053001828842224349542588758851361949409655338461737647654450654214448930229954204667869383487317605932443866591710615639576838 (-941450448520049535573/250000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1693208202392614598630051350206374826754117142147075370591680148373857034048113995171341627390531645357289195817536156883769064766671678344903348488457139444925443113585025418744345680187844798201417511719984510229898498300718580414605989605441801 (-233087009680424201349/62500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2027984149919525505424250182499087786514698176569683430009701037409077395580627986200784370254240543012257921667583554085238435766363009578085635782605279475122874822736165588471399386111085848303744309482664507379546511877317197020046746607059209 (-924165820034095070007/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1818767174633055531510836555384220817273264685862917802550810019376045815935781077168483602067527358960383808863761683628687935678501552713363510207633333927258338159200038069167289044362010867150904451860354355352711208721227402578067772695019785 (-1881025088033664004533/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2037723931063727613618227895573533382314381693375941561365576122678114130429878814957203354605884533138737345240270182243881779953734751126548948978322736714966561751906345159277886277939629610533736984653530888950540256523516989674107292153979010 (-372792315633027946371/100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1751461903951174760486857383623618737851643589838284489262438071975041674842040650103050300340830686934182462721420015703661226734993267341671248609811628252862014924753462945162958940647960686683137948732536571747244544354641918268838479147896960 (-921082031333599833489/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1189045048884295275803523237306771179738883332329822675519420139085891560302357594536259737896734787381751591690434038720863613067890700496580793909825248605555613565489627525189133791389723817161880145197941336215279094940042771655311991160967433 (-469228889791676524413/125000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3207963277102730792564113100542364016964031696487796478129822399704597817901760232085626081341700364848520403266090494445905834989627702837851174421429286954439901124598104382644783149246106369225020028365997190220602790610455564913772879635800194 (-1870739505785925248751/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1951343528796956359890026411947976489724535753105243155635365873420047403989761174948727974702055332574428535631312055583206173001444700740801083946110821215805901838908222697261456257361577410407248546000907203407938406696363945403725541100576898 (-231066772069901739069/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1410358505619156595453480547017895926267802144681666535400345060714473958575903766220589885475927491853338381127306278102434972729855321676195838008516589535699164243815000501439162035263572923195335046383160599236533900927394620706725846684205186 (-234828595585684162989/62500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1230217016563288652966037281744032307546983106200078187521783445556038109626086307217409878866515619436603067910471201586924067621299224967013148258411241566640032775481346013923840314645024327149978187096367706549396146130998288617981279940169858 (-46904563591587636009/12500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2330056872754240782881680525514849566247124632408886571147850243482655796986193707008453175526922393520157990888542999042402342055669293553053294410634542673606249026108739685866372851354118532859924481111821604100577661964482369949891507470696578 (-47070490474572747099/12500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 762250944981475375490799413660964084456778151586403034556778581923089034702458994590278709343503248274651605195498176418997125600777071060699260457425833163552987320547335662390635185990261224048974591537606908701101642595690595925873216284930304 (-1882296283869759705573/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1306067790538738724062458842440246602349755664975526757555526701040347629226322654305713042923922037511397594657082873034754562063735578937503536192306753493883437119635987811349334583533218781739597999064571563410639004039101070807403579065041026 (-117414809471904482679/31250000000000000000:ℚ) true))))))))
  (.leaf (decodeClippedLeaf 16 1317672818485881342929308704846948512770973843586562085235136274009286270677808899482253551466928615860628679528765545086354822320364506028855760023703757794347900416052986923248364169119491047222120304902103724629416125782693131842229033485672576 (-941464878775831763907/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3214346702763369641925199246473011880593875852213835905695840454728510901159965609260246215123768223298063895621941877166543262310367344391196884916616567283287985325504190388428289121426527186180970933184426671070051182699336055195569738498343202 (-28923273806550890151/7812500000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1234712795060000830403021161340002341555235388350534536466891744352974685211403349312212073282315080640123202124583992996357229322590270322379455721770476319285742432010885944809347377169083238351157197723197814402779249688453317671172749343490306 (-46503341105830125069/12500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3264079775847827705258807835929228795343562156090003343205204869809399970985918413181803978908245039986848505369325365711683640230121847054515832284887520924376724027864495032114814269534042588721733277910161910320529484250528764937010042999197826 (-234966245022474101643/62500000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1890909777222814592218547747667420116214602013647073233295385840866409907721882133406101256551201986707953267289445923678651701375631043281454462415045267049503318122350421512889521257331905792739016683695639876794654121349254528841202389418410240 (-933624517171462533909/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 539873419005942216196382420522219816225477006473549902995263835604940012714028541288339773720983940953277388284171543772511338461030959137388749928132538841709052623289749551861290594906934804463361801459563858789003486989360804041813841175019776 (-235128662136255278049/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1978024755048320523379232816573421525347223813258028215285175527768350303548205029475961054061158801425602618956340535849129672284238857487639457365890906438545584907422395704823837301039103123397054493476790854087914978000677572506748154679951490 (-456117221307088689/125000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1635663029461410136041478835107505486124244031957544563256318139462383916426505079552603559794681686560275190957717356087041120251828371070909678680861887987654726081471789873843469203563530702205904424684657694202961730963963484060235274292941056 (-469919574532858369821/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2609420864982910361901826338017776728552626190330970324825957722583875221541175761910727282830661913707630137778806623697402470489015703587017752394179874731620844390876805487920595381824848938903454845688708419101758404077349918489236517790454016 (-233196675086533803147/62500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 921312886895156577172046187189906347078749944808438007911175119884265732361761124787039184384104248582824557751151812167058333802890950177427048186582675277574631026276888746839275929568413839369800433387658280488812154591497312390672307476668712 (-938045162766450042003/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2048167864950813531342564232605286287990795934641591517891227810191958044679170392107664919226162062373590015209679187026237932067587848656549558486294301527747424529526149302045294636009915982328251813341807779358136866996189977470656428344508712 (-234718889872121945703/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 833308276128420291164177510100312754611066703226010599244630361099913800287811497023333563594162005070470026340653795271681288874888597401767089335506787695243918406617939368733665355272240784951768528432660943985670049649716130405463674051686700 (-46983207309835727697/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 680629056608230645530107931650009284721271261387267785531832315409996159960470426761525166123284703116701952819740836880356448646412948614450547992405219498428178300609695661464097175523714113111077138462540349953705227797689212230856755677188359 (-469150111930482120177/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1784968337866288115234107700227602745492195587349702313407160934565007539158739730920694633320152339112041902296267417611080444530783521872570286720771993352666504783774861895730168411163465799482761598716293060004035983022042224327618137204162816 (-117691051461206548671/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1848011809636029420132957099016591186289817923638090570238208035243062830938736422883079924505081437789979141458836957270192811994636110418541379982878176339684994872774674510655162950588290585055736867002480665542919560815617705818318434957774978 (-463864848444593841/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 67586421977760100097235537444126934864538927596149222929396876470600154767592137043613190061032877553536941619014215957741325120844672001203057703978513058546585051600786045426247444657051524594471875671411940217725370623975513274896766608118018 (-1868093547083228770761/500000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 1317033496555197975315077562267471225326959702468947208574252455691367251931154867274243114921090906317170629740076909748117429716762889774744009963318013425705181316724417122455725697929703944615108070849008649043387337598126384853182341295010081 (-1876453614287136542763/500000000000000000000:ℚ) true))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤408) (j : Fin n) :
    Fin 408 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320_packet0 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384_packet0 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough408 : ∀ j : Fin 24,((model_packet1.core.support (supportIndex_packet1 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet1 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet1 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256_packet1 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet1 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320_packet0 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 64 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet1 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough384_packet0 offset
    rwa [atIndex] at valid
  by_cases h408 : j.val<408
  · let offset : Fin 24 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex_packet1 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough408 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 408 45 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1839112979718311694393986692191569915469525572296844753943656252558131095550483627909119383687996625972378257284649616520125570045940046084291681282497174173336320755232029585150224620975937344466955939719686353976488668453031918755924234375610624 (-937333721129651934867/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1018680770413019590042651679927784755806568039771507507537294566646565035664042342128579835909666019720372079402389037300843796765419796550346754876252655097239335891567651976227140397978433325325764668770782923761479221962383126683284573973422336 (-15051880455468111321/4000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3129788543815833589328262943530182792840095142900364088738702718207350313836545394441392386993756767317475847036499090855921099091359424531685720179235565489243792107655313448214447276308488193417921909189207944100697930950946030741079351405727874 (-1802393907631364559/500000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 167319757568755496954343316906046839659621956234162882366459728941729978340763760131355831232372508440734637929670083424123184989765784676686829459798061676354546679130029185685998918934858189334485934969021824874426154202533687229260534116155653 (-376411655618066607459/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 958444741094971730172780893933654151842153476025337155349760356965502586759093573485415163253151149149641836180228146291763403063843500078214888653176401706173147410855397499632891203236344446138903814362647510092256971972267770639075962139869447 (-1857552169461849054759/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 687139669434790236079950477059010049044357273554368502541389356660330900692787172307252366025647426052538908180294711501578677037160739791111554692381966481037930768382973126489182876003411079637544620131089920934927386103285727819471910815142018 (-74829004673150563431/20000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 534793564119999463223327959140977450709347261356557633260307979474955344856532518482442680984732148625901550559345561973043343104813875480780759366102319603489278943121870902863027845361457408323578013182641918677906298277868941351356399494267136 (-58287027326392714467/15625000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 411453790433001344320028883029721391686447230919200796264622303806924934168823849527194276835881095771716468117384303869112452922351594638562546914663137523522211510023473020296274020526652459493262187980266625260929576325901189912283449081917568 (-375309781310571911637/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 676735639446575700034964113792521700526948046259825059052261772442481828840571763976566336589992970968568401587517991284214460362407436630990692656976153949295230412923124462058404866952044208535200624734490448273592528218301452468709781832765706 (-1860404497721795130501/500000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 true packedTree1_packet1 packedTree2_packet1

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree2OK_packet1⟩

private def packedTree4_packet1 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1086941442537861616998798517930859454359184655639916534399450254197846176375950113083048563914779993842615100281553701921519570998369199838081162740350701961545633391738805841906584953216741300607324789457997088879570252194759274783539839304749186 (-7162176896824572981/1953125000000000000:ℚ) true)

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 408 45 4 :=
  .split 0 true packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 false packedTree0_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 605551173227573115233151733572594940842741067797691047512734587825153340875512610174556590305849819706612868328239753049811635548585063122967146662391063347326123754403870538829189116983072913218390384262256603790763948754240818650570759808708865 (-1863663862231989290973/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 777821383808602633379438471359871047079115105085342575197114533658419722165677526321795152243976919236007313169007776831980766946979922473347589622896675986343165942758864645658587012863052279668757479187988772664073134055549619119912430780252419 (-938363567885948833191/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 535095343866950331905324200083664694196886739408927465643268744370551809717859788541955006631920607572314699566238321596793331133488481847976215473753652843737474177467041564761456374867736936480262310354372424324083028529083338740114403235258624 (-940943650929393549459/250000000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 293360155241864748199097265285302394061818429911925444432302723904447987949475161509254511606883314008115625867142196837551294766072796944793982302703459248257579366073596368564263706881071272169899770778203980813388660190445113731613016809410816 (-1879368174370364391543/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1182856506364229689561843187732228885366728286073528765368747524582416580773912945114200309209786851747933971931116077921416393165322968219011806868832622354763828299066473466628427012954730381694306393456557582770421520345048227700055529728069888 (-1869874847449507204359/500000000000000000000:ℚ) true))

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1220381981791035678493259232342487166529014765687425237509290214935983400523946259615882432058036511066217145797092082673157264563783288910917507389356657366240938326663565794636228186993838912295333337357070481350436554847385064970156076562624642 (-187687389199616141223/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 617310190633024928103899041934058083311854206470167684366415985593180344752342230445609422569374280481745150571731426586380073483380620607086025375620241830481357656682235684555037543295923163197154359200216989792009497471062286993269371628822784 (-1881291856167997558749/500000000000000000000:ℚ) true))

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1431239653285033514961480967408634608513546555694157297066753569143289434731331615698688203252548067998125837435104101687239405042690456168979302834629297052963095212337473043144508705821136633605893653332859311909214971527453660655490823232139394 (-933393988246015262193/250000000000000000000:ℚ) true)

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 408 45 4 :=
  .split 0 true packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1659205470247016198884317468641352822648686834821527200838935012253385611148881589239808495501030625820174496453201955881904007214945481731623757357411598508504419880317611041372503364571534486312473269635732936372432813971745907411260903014801537 (-376208002948984069329/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1118854585660556003568955808965506445037685634624894265815972463267200427695185481000460664826334606274299870186320586301078946915904679057833779389827556816247227811831002283095591505466604004526305999675200964945536731391612503740596853397160193 (-935496575229942502359/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1918513898346780164689295512285100220188458976321884500290673336674312620758624117200304186510746546276256040657262880156658655220470127071932017028644261485818081020931733936627893815956137200154156885207629721661418560518446474640145246845554817 (-935150868322804010781/250000000000000000000:ℚ) true)))

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 513740819270201255157798819008607743916037177742967704678358118248140244826239649715385370215353667359087529563664128081961832471036224058363797989673447137340825277856045258218275677185868621362306784926348518507950273243965380179338978098893059 (-235217249338199349087/62500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 928247830280802649778728700173346538991229468237656266155154292513017227401028871603633055340652873418234917353925024240168088620392321090634784024718529389996366736319409695124395789012708331090035917023234316081986781754952149258808641261932803 (-1882639925559098886609/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 799018793315276828075045078467232315911919805167047863852480501407220680744211536901330667611467484939742186516069047276184447035800604161346527309964056162283586679823682403907590655815520449857955040948708708044633009361805454151346465767833866 (-187711928960182328397/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1180843521366509841833283687047223392943589773531019054149323582897360907250442755648240430069992023436997019621140323404177726524223633846943312983522251879422141491835016666119447823822860136221882486911714705433129024395976867479980975517679875 (-1882026393348134201847/500000000000000000000:ℚ) true))))

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 408 45 4 :=
  .split 0 false packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 542430003461529689944957205127618953535140273756360010773691541326986260950057491328156560796163667783104431550710779701783897465991395587146111674085616090610058760575674805327590516518667870223674004755769800019443619225827032878572404227252480 (-376606342699060932663/100000000000000000000:ℚ) true)

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 988609666277408689930141454036215663520407554208850839016229834409602333374199420500268200117804966459828591163314015513245847798317738748359291134568252555883507146680520183469352129347510297943840140411747178318267876265421871933058315222741122 (-1879401891573446176371/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 770494277824122810388096146352124621814183314988845642089506805015750806105949384629642038233355604889550720037600483874251889711059418165795123265748646866181065770670646470054355268196418034026265015868084204673955845154834603372258709478363266 (-18794390137367882847/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1241452646929622316943147036405574894729237848470055465754416700702129688927422619904787145486412757884429106289155043724314808359281942046048111096050886351156071096354137906473387539732721148426365058484414276149042050529941943811219451495977221 (-941344580063592788217/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 759971395688028624877345686415122922565455068563696547794450002502213125924247650665428277061642303688656494114537535616429094215981667462037230063185633404721608375822690903826686008305730836345632386279828817520953736330510306627925066916331783 (-1880588837338658004843/500000000000000000000:ℚ) true)))

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree19_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 false packedTree17_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 true packedTree16_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree19OK_packet1⟩

private def packedTree21_packet1 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1597867942247905597364242790807180564141774399811867158731357390964995008260159432915377146078736422299180199494466121492239838843120938214939570147515162545180002424255464233643137656571344760555749155738794180208505381678639443755737192252235906 (-470728205112240006723/125000000000000000000:ℚ) true)

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 408 45 4 :=
  .split 0 true packedTree20_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree21OK_packet1⟩

private def packedTree23_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 792738070705063401443694783322424679341644728987424885194950047910826941719614321182944232269782351725505159177815811026396440596366109416869174641890961411634392875297012104381271197369106893290639172895987178090388405672834952520544383678607617 (-74862830100324535581/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 299853446859058105964398513631628189953463022010700261006265759788103255059133297468726091120825879086815548836559135217286793572643361605577898029963589256469296033214357480489018949693620683912142948567211598700682286163063503831593723067961610 (-468146795378213751753/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1275105256223631982285163698886441427557349243103768184669298598226578796716435820015686436945120100061897656491714806160367167966299696509486648140535357742054557634734663463797722637429414612933629431727609523872453565035153349771898387879817473 (-936046463861698961577/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1025024135893199279759614841144574451799675052170282305407066410815591676234858845120741850533832823499098901050767620039445152501392226628086145793497790481110586154537532491510563585882095370800016626391328909790151560359166657977886471496315146 (-940153301786584859331/250000000000000000000:ℚ) true)))

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree24_packet1 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1072334453655491505987046640664278543934933615553023833243591278293695100210574473983594289871234740765946058327844830933577358565808055218143065095652420113168388875432815678654927985223292120203047450444423189485795962873927713372055575720276224 (-1881168981215673908073/500000000000000000000:ℚ) true)

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 true packedTree23_packet1 packedTree24_packet1

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet1,packedTree24OK_packet1⟩

private def packedTree26_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 595795920206132864219332407589530073429015475837605064633158032433511394893333464817871036925216541249141388369503099097210357939115054770701552627385630756051538316152974042808066752350973013580344710666429102992767812371656118500159553010008320 (-469171778153679797967/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 845912255987788881493368159420423817490432702257456091231315764477820824373955115850449623823655453965035879707731374452206952613975761233694601887259051640571522502757458963949902973151300810771180458309244951749994719407200309875897183860457729 (-939470021062822663491/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 388038276344002547477037052894553292922495236660882399149241881263142408098665691224838044072721419591986287507525908668610736103576952094655935414692283457914499636131671162905764295521920461976465842063453662880661472499087396198281947449405706 (-468885594727676474031/125000000000000000000:ℚ) true)))

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree27_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 674061114485706433565600823857355632213150433930206133509667041603938976047735205248347795035487826399864834097184913261654907617064205851220932196507130967232709093356337792623304763025451950790359570841717582298463014235781815241972851467886848 (-470217136572000564333/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1299060957622488273449237425097592619450397253646946049003455495613978960473430074806460421028392183014233964528204131478114903077852922093115670399446879762998702717745817063665644873836051768655823220100432851760553809298848771039641620856316161 (-938520387276767586231/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1131750056728981180289254101444469786475807368014349796754696461127209433965181042611693046451452341622822058993196572798846699451461242663151256036675201223026292512230274611974694002333382887094195220666873540455316774086894231584367237231149322 (-376516339488882152613/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 972255918082937512895520685139676140141243646509664663565561560944687854557208119411638386501501885402767386623426630361561069858037336045403460003564228847735335440097090416970003855010621028434204864344526970064868204007613163067703177714020608 (-467066261626613812413/125000000000000000000:ℚ) true))

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree28_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 false packedTree26_packet1 packedTree27_packet1

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree27OK_packet1⟩

private def packedTree29_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 true packedTree25_packet1 packedTree28_packet1

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet1,packedTree28OK_packet1⟩

private def packedTree30_packet1 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1097863415756536812035373971222840638209443639877925689887148441999211327601180119346271681666138000667104650793119220228710645126306738092016598502010771377957441588795835335660325498328024565265592444948241933543673907741137986313082586439254146 (-188175509141113010901/50000000000000000000:ℚ) true)

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree31_packet1 : ClippedChartTree 408 45 4 :=
  .split 0 true packedTree29_packet1 packedTree30_packet1

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet1,packedTree30OK_packet1⟩

private def packedTree32_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 true packedTree22_packet1 packedTree31_packet1

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree31OK_packet1⟩

private def packedTree33_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 false packedTree13_packet1 packedTree32_packet1

private theorem packedTree33OK_packet1 : packedTree33_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree32OK_packet1⟩

private def packedTree34_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 false packedTree6_packet1 packedTree33_packet1

private theorem packedTree34OK_packet1 : packedTree34_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree33OK_packet1⟩

private def packedTree35_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1585501171792600291878375550133308072071229176957859061488064110325104569999174149435789468096985575071296664213669681724471597732760362513012299274251767705189183658561844445630376369978339147591310599235881783480725738808986129946545587914948738 (-187822607157416253627/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2211680836733099561095811946211727265078961561004739710177601645129402517646164614631106415773389505964678327805166049343927752150509117627304832280355516599903157683990779498627471732701743461653489299425356051237243316287581347144523189206163586 (-932927387428751277777/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3164136163379813610121354679381835264000132245919902005057041584718476635062193638167128332746929680252256918952131810124353892870933948520014998070979474236969422682698349181330642558353801888171113192514627136364060318800089180770419676440400002 (-455543522638425207/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1429750888828236290400694198455521580208105399682330137563334743958897353941984002321194353415708197416785595970049063521307262809920366411432024872680714988245863958401523634117771033326279925341896366126186803504177115477923134053454545664630914 (-1877969635666682981859/500000000000000000000:ℚ) true))

private theorem packedTree35OK_packet1 : packedTree35_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree36_packet1 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 2600512788404553612272768999660107656007236400665385708639885964600690364775562906811333818048880289864088431350124266971620512931934825224862076251444071963791546151401749094657600064237569794780613188321970024195733303067612936925922279586431241 (-89689756604870802201/25000000000000000000:ℚ) true)

private theorem packedTree36OK_packet1 : packedTree36_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree37_packet1 : ClippedChartTree 408 45 4 :=
  .split 0 true packedTree35_packet1 packedTree36_packet1

private theorem packedTree37OK_packet1 : packedTree37_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet1,packedTree36OK_packet1⟩

private def packedTree38_packet1 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1788712297735693076820897437933154175024711643459043502068913842934746395715999609042756536179219064190843766442190971452469131426271239067704143922948301555625658970907576355801275260361127127594890291909770256650975926438740954324650779475214625 (-46510869505489778979/12500000000000000000:ℚ) true)

private theorem packedTree38OK_packet1 : packedTree38_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree39_packet1 : ClippedChartTree 408 45 4 :=
  .split 2 true packedTree37_packet1 packedTree38_packet1

private theorem packedTree39OK_packet1 : packedTree39_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK_packet1,packedTree38OK_packet1⟩

private def packedTree40_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1479316766660176133750694076563460386749153398075626882178671721020346479229455029369617099567649361758771553180428404301076671743027383239279257349246568180921924739986897052027511256226724364837077450580067759945641901031329397358139518341775622 (-376597035059628897789/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2320408490292246209172093182434454804787274467800697811269963543147575260020478570380849897897680499878906103616467998115270957942811200749252757853310385015517364341474880802430304298964042287047598092332597801235088443906822912702288884060422274 (-466290415144565253183/125000000000000000000:ℚ) true))

private theorem packedTree40OK_packet1 : packedTree40_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree41_packet1 : ClippedChartTree 408 45 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 681182736228542289489799682320576181294926472310908372860431834781497586851481087070540142816191835750214211314365249194479977659942358805312481852319678487801347012289653528917326396120069878230462682317003893392916554429307417417690452759011456 (-1867435323671147963091/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 681695886823628711718539185941875140716946961832815075527104230448976011358690105135907271709614738528970101151039761044293809100990995637323156807034474050130676466102672200766008675125383418420604080798920160876783383784030419361119855497318668 (-1874503658681423052351/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 613365747532800118567598488511421344239633847552417733322686209408486862406824963121794882687769090559044446673568618870071416603176326552761805977633947710824117401755785491839938341004048526424385832983491975320007682259575691648258457561964672 (-188001121146673730979/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1211129095935091096651646098125680589758980933261807322864527697167921395779315822771971451854177676878526311871007872018124445356949493860204558499003366446394567885380579445013744879353316581199802987191696282112249937115776233002793415078740260 (-1879121689560080058531/500000000000000000000:ℚ) true))

private theorem packedTree41OK_packet1 : packedTree41_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree42_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1283925502549380262164209159053112468613820173780542450412300700485912348996385555492353379475979123971541949351804521278256214019775552328238860507577318478837679186911297798475127259499690142474273151225786760426127117196619608031894367935336576 (-1854803289361465613559/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 379718938555592200126794068742486343351837157657360671421552919285157224231364745282678628389158483015773074267716887704809317353795334210380164897458243113554357972887577147616954389576899640299010632378153262063014752088280700562854241565483270 (-1882427791676780328831/500000000000000000000:ℚ) true))

private theorem packedTree42OK_packet1 : packedTree42_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree43_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 true packedTree41_packet1 packedTree42_packet1

private theorem packedTree43OK_packet1 : packedTree43_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK_packet1,packedTree42OK_packet1⟩

private def packedTree44_packet1 : ClippedChartTree 408 45 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1092294243217718752910162127083831971524574221449451399906776420146952514679280601528454953672105630129106416219685233238421992210402324381106201528720979212055474871735564856152602750860493122203568855296816075127849617525830974041554643108921606 (-57852341242187083347/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 363318097509188490506331331272002844429088664400186307799360846513163740663469816433301846076164304679183675427057325306053001828842224349542588758851361949409655338461737647654450654214448930229954204667869383487317605932443866591710615639576838 (-941450448520049535573/250000000000000000000:ℚ) true))

private theorem packedTree44OK_packet1 : packedTree44_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree45_packet0 : ClippedChartTree 408 45 4 :=
  .split 2 true packedTree43_packet1 packedTree44_packet1

private theorem packedTree45OK_packet0 : packedTree45_packet0.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK_packet1,packedTree44OK_packet1⟩

private def packedTree46_packet0 : ClippedChartTree 408 45 4 :=
  .split 2 false packedTree40_packet1 packedTree45_packet0

private theorem packedTree46OK_packet0 : packedTree46_packet0.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK_packet1,packedTree45OK_packet0⟩

private def packedTree47_packet0 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1693208202392614598630051350206374826754117142147075370591680148373857034048113995171341627390531645357289195817536156883769064766671678344903348488457139444925443113585025418744345680187844798201417511719984510229898498300718580414605989605441801 (-233087009680424201349/62500000000000000000:ℚ) true)

private theorem packedTree47OK_packet0 : packedTree47_packet0.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree48_packet0 : ClippedChartTree 408 45 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2027984149919525505424250182499087786514698176569683430009701037409077395580627986200784370254240543012257921667583554085238435766363009578085635782605279475122874822736165588471399386111085848303744309482664507379546511877317197020046746607059209 (-924165820034095070007/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1818767174633055531510836555384220817273264685862917802550810019376045815935781077168483602067527358960383808863761683628687935678501552713363510207633333927258338159200038069167289044362010867150904451860354355352711208721227402578067772695019785 (-1881025088033664004533/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2037723931063727613618227895573533382314381693375941561365576122678114130429878814957203354605884533138737345240270182243881779953734751126548948978322736714966561751906345159277886277939629610533736984653530888950540256523516989674107292153979010 (-372792315633027946371/100000000000000000000:ℚ) true))

private theorem packedTree48OK_packet0 : packedTree48_packet0.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree49_packet0 : ClippedChartTree 408 45 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1751461903951174760486857383623618737851643589838284489262438071975041674842040650103050300340830686934182462721420015703661226734993267341671248609811628252862014924753462945162958940647960686683137948732536571747244544354641918268838479147896960 (-921082031333599833489/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1189045048884295275803523237306771179738883332329822675519420139085891560302357594536259737896734787381751591690434038720863613067890700496580793909825248605555613565489627525189133791389723817161880145197941336215279094940042771655311991160967433 (-469228889791676524413/125000000000000000000:ℚ) true))

private theorem packedTree49OK_packet0 : packedTree49_packet0.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree50_packet0 : ClippedChartTree 408 45 4 :=
  .split 2 true packedTree48_packet0 packedTree49_packet0

private theorem packedTree50OK_packet0 : packedTree50_packet0.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK_packet0,packedTree49OK_packet0⟩

private def packedTree51_packet0 : ClippedChartTree 408 45 4 :=
  .split 2 false packedTree47_packet0 packedTree50_packet0

private theorem packedTree51OK_packet0 : packedTree51_packet0.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK_packet0,packedTree50OK_packet0⟩

private def packedTree52_packet0 : ClippedChartTree 408 45 4 :=
  .split 0 true packedTree46_packet0 packedTree51_packet0

private theorem packedTree52OK_packet0 : packedTree52_packet0.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK_packet0,packedTree51OK_packet0⟩

private def packedTree53_packet0 : ClippedChartTree 408 45 4 :=
  .split 1 false packedTree39_packet1 packedTree52_packet0

private theorem packedTree53OK_packet0 : packedTree53_packet0.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK_packet1,packedTree52OK_packet0⟩

private def packedTree54_packet0 : ClippedChartTree 408 45 4 :=
  .split 0 false packedTree34_packet1 packedTree53_packet0

private theorem packedTree54OK_packet0 : packedTree54_packet0.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet1,packedTree53OK_packet0⟩

private def packedTree55_packet0 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 3207963277102730792564113100542364016964031696487796478129822399704597817901760232085626081341700364848520403266090494445905834989627702837851174421429286954439901124598104382644783149246106369225020028365997190220602790610455564913772879635800194 (-1870739505785925248751/500000000000000000000:ℚ) true)

private theorem packedTree55OK_packet0 : packedTree55_packet0.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree56_packet0 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1951343528796956359890026411947976489724535753105243155635365873420047403989761174948727974702055332574428535631312055583206173001444700740801083946110821215805901838908222697261456257361577410407248546000907203407938406696363945403725541100576898 (-231066772069901739069/62500000000000000000:ℚ) true)

private theorem packedTree56OK_packet0 : packedTree56_packet0.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree57_packet0 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1410358505619156595453480547017895926267802144681666535400345060714473958575903766220589885475927491853338381127306278102434972729855321676195838008516589535699164243815000501439162035263572923195335046383160599236533900927394620706725846684205186 (-234828595585684162989/62500000000000000000:ℚ) true)

private theorem packedTree57OK_packet0 : packedTree57_packet0.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree58_packet0 : ClippedChartTree 408 45 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1230217016563288652966037281744032307546983106200078187521783445556038109626086307217409878866515619436603067910471201586924067621299224967013148258411241566640032775481346013923840314645024327149978187096367706549396146130998288617981279940169858 (-46904563591587636009/12500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2330056872754240782881680525514849566247124632408886571147850243482655796986193707008453175526922393520157990888542999042402342055669293553053294410634542673606249026108739685866372851354118532859924481111821604100577661964482369949891507470696578 (-47070490474572747099/12500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 762250944981475375490799413660964084456778151586403034556778581923089034702458994590278709343503248274651605195498176418997125600777071060699260457425833163552987320547335662390635185990261224048974591537606908701101642595690595925873216284930304 (-1882296283869759705573/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1306067790538738724062458842440246602349755664975526757555526701040347629226322654305713042923922037511397594657082873034754562063735578937503536192306753493883437119635987811349334583533218781739597999064571563410639004039101070807403579065041026 (-117414809471904482679/31250000000000000000:ℚ) true))))

private theorem packedTree58OK_packet0 : packedTree58_packet0.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree59_packet0 : ClippedChartTree 408 45 4 :=
  .split 1 false packedTree57_packet0 packedTree58_packet0

private theorem packedTree59OK_packet0 : packedTree59_packet0.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK_packet0,packedTree58OK_packet0⟩

private def packedTree60_packet0 : ClippedChartTree 408 45 4 :=
  .split 1 false packedTree56_packet0 packedTree59_packet0

private theorem packedTree60OK_packet0 : packedTree60_packet0.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK_packet0,packedTree59OK_packet0⟩

private def packedTree61_packet0 : ClippedChartTree 408 45 4 :=
  .split 2 false packedTree55_packet0 packedTree60_packet0

private theorem packedTree61OK_packet0 : packedTree61_packet0.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK_packet0,packedTree60OK_packet0⟩

private def packedTree62_packet0 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1317672818485881342929308704846948512770973843586562085235136274009286270677808899482253551466928615860628679528765545086354822320364506028855760023703757794347900416052986923248364169119491047222120304902103724629416125782693131842229033485672576 (-941464878775831763907/250000000000000000000:ℚ) true)

private theorem packedTree62OK_packet0 : packedTree62_packet0.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree63_packet0 : ClippedChartTree 408 45 4 :=
  .split 0 false packedTree61_packet0 packedTree62_packet0

private theorem packedTree63OK_packet0 : packedTree63_packet0.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK_packet0,packedTree62OK_packet0⟩

private def packedTree64_packet0 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 3214346702763369641925199246473011880593875852213835905695840454728510901159965609260246215123768223298063895621941877166543262310367344391196884916616567283287985325504190388428289121426527186180970933184426671070051182699336055195569738498343202 (-28923273806550890151/7812500000000000000:ℚ) true)

private theorem packedTree64OK_packet0 : packedTree64_packet0.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 408 45 4 :=
  .split 0 true packedTree63_packet0 packedTree64_packet0

private theorem packedTree65OK : packedTree65.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK_packet0,packedTree64OK_packet0⟩

private def packedTree66 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1234712795060000830403021161340002341555235388350534536466891744352974685211403349312212073282315080640123202124583992996357229322590270322379455721770476319285742432010885944809347377169083238351157197723197814402779249688453317671172749343490306 (-46503341105830125069/12500000000000000000:ℚ) true)

private theorem packedTree66OK : packedTree66.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 3264079775847827705258807835929228795343562156090003343205204869809399970985918413181803978908245039986848505369325365711683640230121847054515832284887520924376724027864495032114814269534042588721733277910161910320529484250528764937010042999197826 (-234966245022474101643/62500000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 408 45 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1890909777222814592218547747667420116214602013647073233295385840866409907721882133406101256551201986707953267289445923678651701375631043281454462415045267049503318122350421512889521257331905792739016683695639876794654121349254528841202389418410240 (-933624517171462533909/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 539873419005942216196382420522219816225477006473549902995263835604940012714028541288339773720983940953277388284171543772511338461030959137388749928132538841709052623289749551861290594906934804463361801459563858789003486989360804041813841175019776 (-235128662136255278049/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1978024755048320523379232816573421525347223813258028215285175527768350303548205029475961054061158801425602618956340535849129672284238857487639457365890906438545584907422395704823837301039103123397054493476790854087914978000677572506748154679951490 (-456117221307088689/125000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 408 45 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1635663029461410136041478835107505486124244031957544563256318139462383916426505079552603559794681686560275190957717356087041120251828371070909678680861887987654726081471789873843469203563530702205904424684657694202961730963963484060235274292941056 (-469919574532858369821/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2609420864982910361901826338017776728552626190330970324825957722583875221541175761910727282830661913707630137778806623697402470489015703587017752394179874731620844390876805487920595381824848938903454845688708419101758404077349918489236517790454016 (-233196675086533803147/62500000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 408 45 4 :=
  .split 0 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 921312886895156577172046187189906347078749944808438007911175119884265732361761124787039184384104248582824557751151812167058333802890950177427048186582675277574631026276888746839275929568413839369800433387658280488812154591497312390672307476668712 (-938045162766450042003/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2048167864950813531342564232605286287990795934641591517891227810191958044679170392107664919226162062373590015209679187026237932067587848656549558486294301527747424529526149302045294636009915982328251813341807779358136866996189977470656428344508712 (-234718889872121945703/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 833308276128420291164177510100312754611066703226010599244630361099913800287811497023333563594162005070470026340653795271681288874888597401767089335506787695243918406617939368733665355272240784951768528432660943985670049649716130405463674051686700 (-46983207309835727697/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 680629056608230645530107931650009284721271261387267785531832315409996159960470426761525166123284703116701952819740836880356448646412948614450547992405219498428178300609695661464097175523714113111077138462540349953705227797689212230856755677188359 (-469150111930482120177/125000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.check model_packet1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1784968337866288115234107700227602745492195587349702313407160934565007539158739730920694633320152339112041902296267417611080444530783521872570286720771993352666504783774861895730168411163465799482761598716293060004035983022042224327618137204162816 (-117691051461206548671/31250000000000000000:ℚ) true)

private theorem packedTree71OK : packedTree71.check model_packet1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 408 45 4 :=
  .split 1 true packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 408 45 4 :=
  .split 2 false packedTree69 packedTree72

private theorem packedTree73OK : packedTree73.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1848011809636029420132957099016591186289817923638090570238208035243062830938736422883079924505081437789979141458836957270192811994636110418541379982878176339684994872774674510655162950588290585055736867002480665542919560815617705818318434957774978 (-463864848444593841/125000000000000000:ℚ) true)

private theorem packedTree74OK : packedTree74.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 408 45 4 :=
  .split 0 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 67586421977760100097235537444126934864538927596149222929396876470600154767592137043613190061032877553536941619014215957741325120844672001203057703978513058546585051600786045426247444657051524594471875671411940217725370623975513274896766608118018 (-1868093547083228770761/500000000000000000000:ℚ) true)

private theorem packedTree76OK : packedTree76.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 408 45 4 :=
  .split 2 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 408 45 4 :=
  .split 1 false packedTree68 packedTree77

private theorem packedTree78OK : packedTree78.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 408 45 4 :=
  .split 2 false packedTree67 packedTree78

private theorem packedTree79OK : packedTree79.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 408 45 4 :=
  .split 1 false packedTree66 packedTree79

private theorem packedTree80OK : packedTree80.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 408 45 4 :=
  .leaf (decodeClippedLeaf 16 1317033496555197975315077562267471225326959702468947208574252455691367251931154867274243114921090906317170629740076909748117429716762889774744009963318013425705181316724417122455725697929703944615108070849008649043387337598126384853182341295010081 (-1876453614287136542763/500000000000000000000:ℚ) true)

private theorem packedTree81OK : packedTree81.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 408 45 4 :=
  .split 0 false packedTree80 packedTree81

private theorem packedTree82OK : packedTree82.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 408 45 4 :=
  .split 2 true packedTree65 packedTree82

private theorem packedTree83OK : packedTree83.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 408 45 4 :=
  .split 1 true packedTree54_packet0 packedTree83

private theorem packedTree84OK : packedTree84.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK_packet0,packedTree83OK⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree84 from rfl]
  exact packedTree84OK

private theorem numeric310Collision50S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Collision50S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision50S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000

private theorem exclude_collision310_50 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 50).1 (representativePattern 50).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 50 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,false],![true,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision50S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,false]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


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

private def supportWords_packet2 : Array ℕ := #[634706530458495714539443303518777110755428610294066115463028515850815564866922401869475369600121804685178346352464167219153456854658610129027297707339096044080514884694503766923752701903628574723885530535587783634651799112916908584968725562243781654951763495287284993045474797256191033677995055335728279454049263418568320041197742206971538963113139554203693525554318909457726357135976340342545715743379638347987972,
  971442554912912702070952485022270588765864400394225032934555822667200042859135510947889241276749387646382866239368581076117382967898627941414176814486020699456414679910917325475762494601377168381815371819937839896478028572460044995757114815572167267993962873014523629682845210709982571442468487537187026549281190153088556753358875684414588892679406081782589845439724923766412030964393184054930630396195054366178834,
  961604937545126377214826842011847367329056557359553015549553079651574790637096586395266139612498719590321407540702072615367464625851537619830065442178243911074085965067642759770207059022034325304151243021119285321998417567259061810872185283225455040721106022898460286231913362273666503212239426915884617587834728392794114798743162446054681582087936803696872886422612318173441843209922858900882530078351239254964860,
  657017009489966616247722764633786028352135215866933429560659006972484670587206265284009732281076426692749551984752506751233409884552635784574059103231523208872291089253982033751707487423210020532597026420296152098750678823334856601852578997382749890960675660473873031702482039950044173015400496454175220096773214335202994075500695069698748321062627619563361750353418186980525751113727080487232285723072073313430220,
  727427464889647994623189109930059195440674863403503805595567654455980381106825693063736407179723278810659791069400958964597689432894842686436921020208880058743232768239430436383488397889567963467468864824935911734396286306452202880935200908212775561153673129695137653513159429864588809423224504827934834225799504106518208319695585210256781728518305518660635546418805882045296138016601516236126802937840911828029909,
  304571134725490772824070598027849654547432058832753216836748097680042308063921312933531098007116412369064309369650313816218509562694879900159302331870819162085114784885860393355938999995984545090492943018385212086779420867125337807804000592672911709906832807587363842931257636151011682810700419468580559854090772494209044709150243851672044108242048187501769811827586632850486448701122976072657942552746586750427129,
  631020624286026676066981665724704625822067610150515903285358458807898993011984752783199221325164871599533115983141337568524737495891207829081189448208074270266052547010784321055286409718029346760886156184506255089158455893482964121130516680808373812577786481018681285143150946824954472731867632341149127959871241389980776765078357049990823474569434584342463704949304105287978109002777500149152678334442264013385806,
  720179440282808745284559826809624133587161890925591809165338601869612243874743116452010349697944528475819583670546866375190870936687284448769598775586534966951754066018804078041978780710944241679266223970186408616124503024168979126753229091972635239211434749952273375400744809560608130746691684363231593485155200191546897475893844632356382401171351047619068192438215746531238456213043342503984971278194658997466786,
  752469001748538115005074848778336313693202193918831013022216723419605908515079080962915924141071560893973897395931021006946108321530703829987545407835033517511312446261947215318211618699006990067213841891749896329639607636569466007201467993524503247937637895477759389905578995860447610323579511844112054070670500287126862767808916206932828585859427748876291506174413604724441191342986870996281540641896625116926002,
  654949839476135602297516511798100494844134100920729501825469996601644672421312556494538048137998467521720682335168405481203846693093931092320999062462401184572946130007026390089703892544524034169153762559882358091239660071594165570587970186869316466409384255656520987894465366489653437576451551746225930846725387681653563084997966402584025424078110323745135462206038529442000057696113288914732411869388478539763267,
  865279250713234941220853816974593180792136004634558320232553666103402684312063460993023271492154807704376860127421474227478510365964158408260916407456750341275491892623676653327077746310308412523336000552131255322592399481761620774949324678430266300328271701129711718623408642774649879614048328304002410265601408941803502579547624114342173502136317882391835027532961659248442404442579345962630959652751749913686203,
  802002289985859304155027004366065781163248652145151183757809453824964455500471214321417398845054539466054853324392469123320391441182881641716548120295429740239795578344212404812004161241449122267538455795135547299247902554512528812989813862918430665894181881539463938317870125764492763792235483671522305879476939967525957349756571230412189159667676834383505909498127199670711171549869966788812155490885193721360092,
  854331626136761057448954220253167580856939147605714674810811174844578987104159238547169632423057215995808791602586958622716846116413275905563513634600468830536646990748620359460206102977023433716294737967862705420330012405715061051593267998129988606988847286441507502165513049765749082719783146737308273807207174263794802553714232886666639265615758524810186636531455416271777027469779911469238496808039693796062892,
  863819254815988165162526575215496344849986280921983151837526511202224727265255107406878997016171534905003197877771180490897153146412727415410777764478367469795209191627620726380611601610243443064850889731043666233390502952237627812417318055126240596974723534546804891815404441135331037081319746308647352674679344495507867341180783331637343832493103107551496451724205127399988648900236241215311687489570483985003706,
  752117199076103137188192416342752619100770821777737502013365040552251571049822374362587976019564428531597562690833086317933906136862790952562898471877179776631356904296649860860735206835750020000912463652697219508124109729417181129203681683159829876455613908359177111282914803134468589630432073763174362545971809585795359736808351278235982522462693577654015340143929599817395670482941251071185598491415690801042516,
  754584747329796031094628556621237231555927216683085364352425910219922930966827309566436568984571784465371284668706250249155526957743591635484464738889772855735708567718406137551663001837940832896082378254436750004925793018566309599622215605024911558805692826965936947583274609927356974506200595438387213681110357420665448632776496169640569375962446477650911387027423933027495049250833572868115281378848055697174847,
  494995537128937870850089150980942702748497351983601532989813162534614831062447784267558370784949371766258406136800052394581528952590332569867269739076273907481097666418419227296262440530153294494857679243858416481318377208384830562623459294790692277379539380203448728213523193524621121332237535567549537061257461043126613470014495578788642627064931564545037219454134253861627786548016168287602132708510472483264257,
  796839535842285691562839076957858907403554780165969938761574613933122052659746819003615433761502090732916440159734189515164786622159913519962116885702059341381780046815135621923584656969127740786993546970104109065302905872611260640514648819562975813286559726697221518770567702012479882980728513009276661418742910470970417305563640721504986635215494250667119971884428491644494612318767025929193791769267976834847615,
  867587019177740368903438791244257281506078940213153062700461955139662352044591786871041792050279668269121932692550663544294255246192742354165602772364718814206263645262310229222911020278324779511186516597027429187187751907599077715101991941252759142852835927984255012559654352425572734311044749993027218083137163050980319719085431515117164721442366621141672076213007217244742638909809797951091529789709107129595376,
  889950122424509406937073146056824182047236105641659146438212637643781536912813193245579856145536090826660514748573683004629139565186115290158143908730877534937882169042449456205395647449660540752224328892518997067876814643946010782220299313963183336284248544228222012995553881803741478463667005463273678111604175255331614970170978989810749275496067615303689547314210743010425677683741176071539476338847248801252123,
  932395792928887311448765098876576534959036875560696216479348776000361356599269563007748427202870597253395872614814484085559589711808612610807863576354070027840092281756056513564533660147828198622190266475440855195110627929696431897621413237443269638991440993507104161458765688444601252276810765187817498993356730853562579892142973626562724223771493642256955880359436926832285289013837440119849322938366854557714202,
  995016539507246723232698494244537137992651554008362590521445710382229587727810606851033845606932379592844433201421681047547844547598413358450454413394695834207484474352150031241062389304833595146916271005725911460025553150509949178667005910059427189770841029013561963992276260885717001537829541947222230431402768159000827070160524455121805682710199721185648970777007541283096080915873288334059211828552760774204233,
  853685370499704541778970647596053912029879784088365603075025700910225329674356799540727742916028990200764122971660865297996116356474886711358262435390045528012366143859508617702611828164531762653874585083136385867999655468821239537553163288726580993739513359872446625818593073497145840534910771311055311894048256801674776996409905634973513090757377148822436433455145548839532227151255962428682328591949192824681496,
  791578032311981979406396142743100772398862082231639350759036432294988843655468352200351382065617206577774272878938466580271226963964975698723339472654162217991178698067284538040832374480447397295199999924140335044425734488600553529142668412240122415107773653015990762045809066865793804700433960457670230547381661712228396981230679705659494115149129366371688604786945033363807927681776073566136996937789733581745122,
  670980934774177271165974326027367117250724095862559154913188086424920049563008867675780362500374921669577236096793004585453473206694468150618053159380355483677421289566923304652008274383409470826271012434109958754448841510870014993556693421792137751707581989323097047958489984328398715592510429126365527816268670982688728192509178868460234409828694738366295773375957144938370345788903749891233517738613332248768440,
  1125885349689073817203268924056635370605849436141275876681607133556332430012504557324798459245002647034462619314771441534112912478]

private def model_packet2 : ClippedChartReplay 64 405 31 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 false
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 553703896770059122005587647918465785044438934931459809348002755923386998654813341342796311206995734778246024292795398116354710222992840156003001256839148530064721394856515536319982236624477787676201827311845120340436387808909151261910852823843072 (-936943002443007411369/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 692101870331696431917083489098144771192509945529881843546892629305115355390576977473234289588977156550944219719555553189182504544547749117188861438685891277430676837207829275714233495038692718918082022282361566618049547101490967269520307897569536 (-939596765516359842387/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1748119665904419045132977791085617852393698026388020765129586475021591598182587118026402445103991454971848485912277154072884610076430352839867056896880189509078785518972211897272963738356819977802476989113565418826269963641086462420877196547490053 (-233704587240621177309/62500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 750094034652285802009153139269394809184664409332784410448487334975792232456542404088388154634807980822419115342891837672160120249137531002981630915156373991011726471736193182861692823600566040403784676042848592345456807963948385541798430884151552 (-9311207935679888277/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1821849568492380159282629892546603166872511592849132871848513927836937480156798073818994376441864389225835124071580296748776262811933725124493232515017541246867661492499867690876865406681160615348113252745033978090531201707653559505480773865935109 (-92011122909465800169/25000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 559315864417131031856680807508391757511883587016491756368190893245055524543997149764170435336058105973196722891328049620455849060188865195692929475757455571909118165021623220681483367861740635497246357518401040573397942498559754494093240762794240 (-933927180785825808369/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 878087613568669955634617312645122369679934431753793606762489574367109400405518644924490405358264008863539091305149556548891873240384090889111552521771872705484807699634344919668112303360795754725232767115804174755053535830988536211972649554800896 (-376034169607440361317/100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 533918387225684322593175753432994694882074427728200834304075603401506943488281491315279562587004019580248841746977805593465077967485348523446459963460290971276419221480047527054879985791561488916916245141605531125105486094097123097273351156957440 (-466264738985591407563/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 665534990109083594118304784425752396140994469548810226422281590964333209588806521650808648933409994340405799889535737601439370097109055404187731080481345901576499031203043730320701969478269286773362392985533343542808221291833996830615519939399936 (-1881839800106750203617/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 830063557792745368616867166641656335664614977287363542538373122450943978249262849942940791058065987234745888591212526332372709464647007644590710509407811202310710852641708221870677779088002889086931934256435189031793876888106236078754304974119042 (-939209773980692142453/250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 378836025722657579826213479874676193960393887774666177284058236538798370228133874393461012307775874440229895142195647003557370205230336268248195523146362957240919238584404074468891694491238826340001860879980116528821803686581308777737562423898368 (-1878473141632719108933/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2295449799706799910793836407248840211094683830129192115177559285894673701767959698426535731717653680680472637244085156203619719316064280307636323388408010904744563064470678008041666781287454552756976879064103680360859435165033990902702449100718210 (-235184132106188634891/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1577583842343085365887801820167973795788479249772527032456233578018294049698551075895504059698945379467428906090077003142353749608729392675673834525708775633542876577263534563798283720837553721680794860760269627623490056844867832556262568637218946 (-1875803953294164934023/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1837992649105862766877483765502857673871942595267609522399350799604082336018528284957906158366128695698415520125532824183169494269661071446093517556295107277528841574237785698460652041504413079870683899446535678969571137765515645152754484738642048 (-1876600648937477599887/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 763156075846875823190206208346374762179968471113615248799578883410183973769284205028039071028726937244382466932919660005368088522881224196948488358351340986387661241103385705466601193635420348579355296825786230728201093273593437244186160174960896 (-29342895426355103187/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 809943761931060029252512230763425944607129022556965403838669654914348008733524856640878625721453393398826889513082190991892561569490888270709935253375430719917861362915706453097127557184538371124306513188007519354776703347943598743153918329893120 (-1862748732178427189127/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1299908889426581828215197302367673898098489393914376682703485519355969519186588045569214237996134111094426627557279173101335206778124745521575420290009993055421980721138773006632953596828402795867550682957591725557020164646448692760924616088236288 (-1882354629645303858939/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1751233941207750959955859507457117108981342905260900660595042586467063743987257404673504325733911230432344917786020969972434390743662599759566935612821025406595516715865998026691135371621945136674942179808110540548789453214910607761820061771034754 (-926338776462861205863/250000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1476103330689086946655390578853687433360398783492879493009777662565227477749591679608777192172566255344860869374488098153554740214063691356791226731509605991068362123554512476315386753255195684781982874349141510436168472036175779086191336549908736 (-187439375931352733991/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1180524185987810254318319165349223514000347856529137070966182454248928679456409594384250233995920705805784945182120451057025471898269434990165911173112169104305528303152631809384076575805600794627459615701751603096886308035526701704724698276925696 (-376530442428630876861/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1342123229252408213388223371403798474084289313778461885926587040701562126873728579735510712152230843473573240814905305552500738495922371391361243738244307194000881545876146309957288856591854680692572937201653884300434141715855701963425805138063616 (-376354443908585643267/100000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2487156334670145623774714750739762443989130236295890162677951400888416637929192964081616322663107656157882151716659402106830868529445810444685974012794806011201539679579647166469154884873199974561229376841777167623843694038048332855147598006309120 (-1871462758008969841089/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2289754117222277288014601303129964679207536753160915737200034216067392342360747252806096170765451865424603853254892995248334561040707954675420796749769925515701038142824222211868869915431865148984912418117206325747912306396725129580206854964920576 (-469507832283057432489/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3256280907842221329789993443392276981975265752440590920084378173851451054015573179419511771890146451950525197088887478184486111600501427683816391420141584724053591178984154727824352002515924150550857263282075649386905536569999564474826871671783680 (-234404848261430232501/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2134962986458992441359583078031107319239352240165353885124053162746062312321575951300940442175820771239062121636479963986640908891587108953757469072563545331157568268794707035463389292915794396467963177323330135348999595816042249338800093858963586 (-1878559991576663536701/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2339928086714178202908672994040880312908519164880219950185930831177213784384883600147842593741617499541313913370210347141304901174228747193491081196828558581151121453502780647796721367723748680274957418628430192588219648221836587876314399387767051 (-937965394063714845087/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2377440069830530073224292679976781440472696650890446764693346662681740744953992905516243401594161556352352892952776042142648951157087196274397207540514442342203117261066698716258723378019872248975756763773556386584518553474345797960516783857668357 (-235326303861991559097/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2046619374880365773675999431291803542972841581832137156609801745450416526464826852061380684028566484575539155830558800789007367557306713755434862117491329139725359297169477585803286433867391973849712228591724491761911987055433268721851052226416904 (-939064947531975433419/250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1887919329031256143538879881102243154688743992930944549357632280487308771474062119534633338608044163631259841600609875534860501915778735761020369701107555090486243971379208078042390445505597298140884195715282980949351319124223475101616651796045954 (-58235160733893020421/15625000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 779580176803000318598725936374027906228264645535508298624752143431367490118085737117163770119078067547702750746136580846064346391109138134280199757364469440586745360032395008913921503725979995927583318862519013834150819510017890581771642937901312 (-933546890085992530821/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2129150144877129460518993439104254703016164936595850094576511997874350019426940521971481218260535241651253274448438282099721651516203946410567614935724993841688125221685208963297862718881672129640526197681927411054407355838054222924243789829402880 (-1868568925702339344213/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2057758501365942462262352019085433473450714992904952349264743193902565017915972785261365432565583560595356999031712683938258830024065884873608947993949406392092037175863455704170238350163302089498006129329888294210664446371422284850428150714450050 (-937976380463396902671/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2059475489035477537479151400566843582273004056561907225419859401588485409192436550100043977873696130972401950729916475771069059671402706149503473255786681964434452478309261877188622576799543103685095682791071115043898639580556020763049879761948802 (-1871511537003518552091/500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 865958886019232017348695232327107958625246840143009742653847831826533956624983000420502840938307095471501376879830802827045321838714279216300021296366734483159466626115003683173949791338559925155613803558211679912044003191396148050363741258277120 (-14681191730190119913/3906250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2199792105609382540392543762586259498659880546406232151132954809360380348034958438283754391465127801507057293430657439924700850209978749529053082460851295391756297656175506458594690000383078528498623681381220885565396170126363516852360303121145986 (-937422793869600363711/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1504949447641970296808224902710128709337267866041436510127905190443113099586712914301510992107714266189175984265821803588192837792658233575316145841197910568222977224246174089281278480563349503622360196830460629718251069910896595929025498097266818 (-7332970664229082617/1953125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2952834235424225853269460714512197056145689718772110528405963196145021617303917664996055483028880605114775798586883021775608809250938560356088656131515286089694240473648209354669065708253639411527722376588357835563691213138929111715080974331179138 (-185185019245294718973/50000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2827257837786692135618439358219542483889170496982770153727254103286635892824075871645571489954686614926620913906418206728982173491679252246149628775227636091069714790185177364926092867833717752865211641726158847669610807501236186027320512087527554 (-1881527048821118968533/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3162587647262434115055291856780539312318856894844138063309221583628462074684768087454900626148362022187403164560899712145580947758190886417024159046363146813454370010292607340330469288534654692101861210692355718169988710636228107610562559748018305 (-91064117520162183159/25000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1162268751333399136940403936215267275726251387625199214562180312885228340946604065180422245304666613145935235717225186295099190508985520143069453731267309156507664030677407421569340884930378610816240986133378029307973387575486459723248411006918912 (-1882942623578026835361/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 815885535823246279858638450631953530461848878942118351942377501716586333111071701287739826330378439592366674246724976114113497396807049818321830523249326017301741343004033439021792156917740525940752441971464478831733247174711810447076799147159808 (-11735291210731298307/3125000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1355624630085489690392272377150202815079567652252875226888225982813597680514250996603180304638215595429333052749162537284998701032661578526008662144576465601636578533283857199633537412753859592491393105436966111390770487312771397756886767792079104 (-234790772392262302959/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2139583347428488095180626571777455598114827966793578878149726554623984136538400591543257045006411224173413852361087679652563076247431682163872616526589281036961805258698862197888857754563222215304500135841345157695790864236309374114209607940940032 (-234926200865599670673/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 943971711580680789770324798139434606880193578737963808520928927540749473114361692070314791931625463340478263821002925702426383476371627753496642547911330421441920166496662231228619080430194679674977540709412268576030422877847476089371988080996608 (-1880420710262948914029/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3079133383313647868686309090454803856365906706212319152929531036752595529548853427492068480583750670910594273652247871687119809446081112052967185907190157407927471713194712221990065373414868303624308612768081320176888658158404027131969956560490626 (-117576871799901780891/31250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1707689280408701272213016878655050179428744469047940533654359128006246820710126106632355757648981427911418746244631690017236092693970953390873698255515237776181416294858508811822194858750857239785443097526462650082763369090528608982477287575748736 (-1866091765493206457361/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1984863819679562906480702368640201449466019031972717477216907343048401368107999563938884617324331069678114617872147833125416782885520356327593550935941193524111022768180490753333188244689530911461191452173051332512939321066066400967221162087305477 (-93612539086440512097/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1492981038955166449697031858293282294945591168968368914644901862353560781376045267002836360057581538105120147937061820189271107399945001984789633740842792035383124247321178789369618510999437727737121865462796353154783361742714921146477886776029445 (-1882550368271883701091/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2404305395792877640889828579033331198718849930206488860219638373554491107626084197368271184552203721656422114752386400423108589882900041000338693525221171700099563626139455708815571415642583339274909521358443102858324133033539045131788616984166664 (-29368886853636472983/7812500000000000000:ℚ) true))))
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1795419330471778128773329018314244270428970760817993616220995392570920984704047315396471260497010524789152968116287489491791569790088486293038745191696001827670874475454366807256294057058996368372188486568833109539890292588643008112938300594880769 (-937666766175974750589/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 706638428311619882197548402836927944588440494838149024869083817605252595934136124041030159435053514490349086074305815564743371583880479793833784382883418510697814296234058155241928264673904241517153335283982389413462634980682763344884701417050371 (-1877734372207915623573/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 483955866722713475788540708963514894290346716198665636609129636551783441055405810695801194001403294896171478207795033204648854664956931883476659794002899646959606224026979524630836436246830955482741802709681762461749559166379360792524809573171456 (-234935909990154835119/62500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1466626597504876171195906475533758359536126515956861052355516990144845673461508357346289370655743458786145647552754211697085192008332722210365762054117750688276601410218949001359118571629605960351585084361344078678677853590741179256050463547834651 (-470335423124741197509/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 780437355267733281687495377775405053790652352563345438732870255821985276864939049237489535496133572214140582980976562790802397844856392893093223029662510310230792809496066960003343177749657971463584697767559352054616004552048333600630882522890370 (-940770908532915386121/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1121173830477423867452005893441053165736849939625273363434323764864999170187929816738652842301766849960231628648130442572782785022989981198317937217687175852064162226109162496991460693555565397121239176975164616172438612900312707816807352418820381 (-939028608113760739761/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2605750487694649594981241791192439104204003381607244695864101487088431620603622064474232380709567223179965420953051443608604630991209902631349834161735637911874102372601421444514316899781597764073410124229592619320769957248306837144244688424698113 (-14672238181205398161/3906250000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2882520778590517658573200697596620513173296797502491726495462608280894641892931892604501934105868935941520653964016189321605522698201292851723004200700270087063663099994925937865790840699215516867404588266020527631826537161514833315834652681732380 (-939435392403934695327/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2591046057241992365671319133006224117496070916033701191414299952636768122378186027764257185241492462024187457149403856150682774261397494809112129930113929280625905184554670750294813949717676196547449842483858429314515691730333636436394368991965470 (-469988967027949307169/125000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1670202849332031848192722875540888765785006168536121063529777255444431111069251223712374005584233034871571671858924357131214353501436958823471680788560443566526475784679518072392587311577059507616661759113504305409315214725686938949227470961086594 (-235292611225283787933/62500000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 367758291854339803227959285407318065953338514292647918672361327619196457111733587263869717685750829631514238039821245995856265097818242500396791437115253761613869875086182567910681737788819612423012992454353096691446305846882529791017916031393922 (-940527078382984003821/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 510430384526658839738109708930660816357749785019806055258879431944940933882407231611294024371836551095511980633420249360518820987432541408386894847187865301563667098267035960029968795442650970110979280452498768534880209302742611365374938709704834 (-235171969087542894123/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1019359683679398712767797208897130119798660040678772238703991207401731836876692523934709250175630495700930990828276524297061423005804787509841295444792758719668128394108384470837807010416203911154510170432963365645618369953198780491261998354755714 (-468740285235703611381/125000000000000000000:ℚ) true))))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 801270758908393893312484292066002962578338470360972757466207993532621436683527135300947491259701980954649863430630226162589883320594625494758370292156629453922174418263385512805762247093027564020405442761385876017886729504904905479072108964221184 (-58625177042901806523/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1242493039509671279281436993246193640018182250089353123325359168471799701472583093754751593221202550017579344520259534815956249992817544767954967074948976620945197243624581691082567376669029083923662679282989512740340118107485524165248388552511618 (-466426538089447320771/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 442085450578807496249005328887867636174759151908553370723859625147264483105581475117072181412846946388715698710736282809221046976190751523916937857022748191888999275086281737157634511797063829111832582335393561190353435295632942273188107149402241 (-1868526053639526338661/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1746364493433483575848167456676318246530197141373848916240211766249987314521186184344700207676611769911562899558574276527018327903944513785858216637569314062710968678666174420723112324379259875535608662904265340709687290054013489122840626819432709 (-934297002230809400583/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2839707203061398584864364894044946352626353957811026268354545913375985942787815266427761153754876474108718636710556174603567230276172295718823150727751123226098699386674692616923540370522209705273804003698412392591652339143749558753407305658302594 (-235063965849514766229/62500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3072514102689377605159355990506108753021639916490093116521413278717880340774370346204832436810295510248701587031561014311960209578209936317114356209306871452840919664936087196311056446404382842875058649894877433229888778622139895472695390260744322 (-187699267855319066223/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2461023760981335844707079862582768946465614667703261901948947711788241808637231348131497500731233153438143894923604962689404311277559575937628757299489462249060239195846496428211156950400033901466901743705468617128794304235863747134963414012219653 (-1882058356865839390737/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2763971009537082095790680138502042798692370363671806601951316467024978245032852302793568447643966487076632656591805065161032681399876017003394370990109291252480767566119223990284702243927026806027735196246263485991993856843356102810325731571822722 (-1871979992935925732121/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1347087435763030937841736426460615218236143790414837813409867183402409495295689332987802464492234982700126253969014896996650779319922071819008335039429454907329795520222879503832479834455069655856653055833820087161384310688313945594069013314777349 (-1882218207180628653891/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1654374884494365359440180951004591213358134649985349607023085423577223025021583709759468535687143201723942792977975699994539723581322214853484664108384295935466829595556801489194559855813080590960879025700052636229700359961877430810621267746877570 (-467920395103355300199/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1025811430441043317883667554406052371996586834791110722959896017782686680358162319612118310584139028364192309662324946267898104453225899153352546012095778786796718479326095169440568909116011315939318386625566263590904308718699425851083649915936898 (-1877938056828777979101/500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2736821251084082428375144095425271407108856438000019873955149032882171829490841704814966304689681070955226099268913081413815945657783302115350992142019013968239095614548972269362215140224063230359418934519531584674262457771436849873859967398391938 (-462869386822710033009/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2754076223104247161960748844203052603857044154879596526282295392909473639400970278480885285787778196524062947729223010948763850551298432011633335910099643179207683113647472110371369623017872107981967402679105998785713737139239421248965408904073346 (-188152986852752968179/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2070371649745156676200346241075344826766925897889290388922976497017881608998859189214441786646230493749853844965816382391529994018554747605691430848362112037596626875575487334870225171614395599746457194579181146969582835224221461807302481313513602 (-933730122909459291/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2718971914136792641709136735520448719753898439500610538025979651715963922553494047805471373492173186221320652643034083151355797599819602074334102356384068923688232760664298592307453366095800489689374642651832004699829694852093364400468117219803266 (-117300515165362495767/31250000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3227757720744568266607931888038494952924575339284531465661068207758077217694182111030145364704041802883879639240768831152530022380736701868825915345369304211284443816981803840231845600250937020116982063378768510216073108022079048371641582740947072 (-464703173919981603/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1006016778423754838526314073737340638594463614394072220620274921491021166359632824894420087221006892020747654149911799809413542843656489919926181332556118278199767973296302682435246940347040675088945994520618286957572288836701089409079620381987080 (-469353947637034714173/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1698229165166710245764895779481472134014627370606229250522173930472589114579273514581691480155583242323974373024886436780662673193356384433040955701339450408297988370059255920525434728073858256010676501297467565660396384033531987792959013044191362 (-935240501820680270487/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 849744879611606164442660394239362387380055671184244298207647636953850607287347066149621312366344635259099735892876205760989102677493202516839498116217676018230534298735933748154140569540072444757230462936316576715225624579236431598619690280431745 (-931485319190441411019/250000000000000000000:ℚ) true)))))))))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤405) (j : Fin n) :
    Fin 405 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320_packet1 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384_packet1 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough405 : ∀ j : Fin 21,((model_packet2.core.support (supportIndex_packet2 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet2 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet2 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet2 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet2 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256_packet2 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet2 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320_packet1 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 64 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet2 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough384_packet1 offset
    rwa [atIndex] at valid
  by_cases h405 : j.val<405
  · let offset : Fin 21 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex_packet2 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough405 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 553703896770059122005587647918465785044438934931459809348002755923386998654813341342796311206995734778246024292795398116354710222992840156003001256839148530064721394856515536319982236624477787676201827311845120340436387808909151261910852823843072 (-936943002443007411369/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 692101870331696431917083489098144771192509945529881843546892629305115355390576977473234289588977156550944219719555553189182504544547749117188861438685891277430676837207829275714233495038692718918082022282361566618049547101490967269520307897569536 (-939596765516359842387/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1748119665904419045132977791085617852393698026388020765129586475021591598182587118026402445103991454971848485912277154072884610076430352839867056896880189509078785518972211897272963738356819977802476989113565418826269963641086462420877196547490053 (-233704587240621177309/62500000000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 750094034652285802009153139269394809184664409332784410448487334975792232456542404088388154634807980822419115342891837672160120249137531002981630915156373991011726471736193182861692823600566040403784676042848592345456807963948385541798430884151552 (-9311207935679888277/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1821849568492380159282629892546603166872511592849132871848513927836937480156798073818994376441864389225835124071580296748776262811933725124493232515017541246867661492499867690876865406681160615348113252745033978090531201707653559505480773865935109 (-92011122909465800169/25000000000000000000:ℚ) true))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 true packedTree0_packet2 packedTree1_packet2

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree1OK_packet2⟩

private def packedTree3_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 559315864417131031856680807508391757511883587016491756368190893245055524543997149764170435336058105973196722891328049620455849060188865195692929475757455571909118165021623220681483367861740635497246357518401040573397942498559754494093240762794240 (-933927180785825808369/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 878087613568669955634617312645122369679934431753793606762489574367109400405518644924490405358264008863539091305149556548891873240384090889111552521771872705484807699634344919668112303360795754725232767115804174755053535830988536211972649554800896 (-376034169607440361317/100000000000000000000:ℚ) true))

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 533918387225684322593175753432994694882074427728200834304075603401506943488281491315279562587004019580248841746977805593465077967485348523446459963460290971276419221480047527054879985791561488916916245141605531125105486094097123097273351156957440 (-466264738985591407563/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 665534990109083594118304784425752396140994469548810226422281590964333209588806521650808648933409994340405799889535737601439370097109055404187731080481345901576499031203043730320701969478269286773362392985533343542808221291833996830615519939399936 (-1881839800106750203617/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 830063557792745368616867166641656335664614977287363542538373122450943978249262849942940791058065987234745888591212526332372709464647007644590710509407811202310710852641708221870677779088002889086931934256435189031793876888106236078754304974119042 (-939209773980692142453/250000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5_packet2 : ClippedChartTree 405 31 4 :=
  .split 2 true packedTree3_packet2 packedTree4_packet2

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet2,packedTree4OK_packet2⟩

private def packedTree6_packet2 : ClippedChartTree 405 31 4 :=
  .leaf (decodeClippedLeaf 16 378836025722657579826213479874676193960393887774666177284058236538798370228133874393461012307775874440229895142195647003557370205230336268248195523146362957240919238584404074468891694491238826340001860879980116528821803686581308777737562423898368 (-1878473141632719108933/500000000000000000000:ℚ) true)

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 true packedTree5_packet2 packedTree6_packet2

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet2,packedTree6OK_packet2⟩

private def packedTree8_packet2 : ClippedChartTree 405 31 4 :=
  .leaf (decodeClippedLeaf 16 2295449799706799910793836407248840211094683830129192115177559285894673701767959698426535731717653680680472637244085156203619719316064280307636323388408010904744563064470678008041666781287454552756976879064103680360859435165033990902702449100718210 (-235184132106188634891/62500000000000000000:ℚ) true)

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree9_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 false packedTree7_packet2 packedTree8_packet2

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet2,packedTree8OK_packet2⟩

private def packedTree10_packet2 : ClippedChartTree 405 31 4 :=
  .split 2 false packedTree2_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet2 : ClippedChartTree 405 31 4 :=
  .leaf (decodeClippedLeaf 16 1577583842343085365887801820167973795788479249772527032456233578018294049698551075895504059698945379467428906090077003142353749608729392675673834525708775633542876577263534563798283720837553721680794860760269627623490056844867832556262568637218946 (-1875803953294164934023/500000000000000000000:ℚ) true)

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 true packedTree10_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree11OK_packet2⟩

private def packedTree13_packet2 : ClippedChartTree 405 31 4 :=
  .leaf (decodeClippedLeaf 16 1837992649105862766877483765502857673871942595267609522399350799604082336018528284957906158366128695698415520125532824183169494269661071446093517556295107277528841574237785698460652041504413079870683899446535678969571137765515645152754484738642048 (-1876600648937477599887/500000000000000000000:ℚ) true)

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree14_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 763156075846875823190206208346374762179968471113615248799578883410183973769284205028039071028726937244382466932919660005368088522881224196948488358351340986387661241103385705466601193635420348579355296825786230728201093273593437244186160174960896 (-29342895426355103187/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 809943761931060029252512230763425944607129022556965403838669654914348008733524856640878625721453393398826889513082190991892561569490888270709935253375430719917861362915706453097127557184538371124306513188007519354776703347943598743153918329893120 (-1862748732178427189127/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1299908889426581828215197302367673898098489393914376682703485519355969519186588045569214237996134111094426627557279173101335206778124745521575420290009993055421980721138773006632953596828402795867550682957591725557020164646448692760924616088236288 (-1882354629645303858939/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1751233941207750959955859507457117108981342905260900660595042586467063743987257404673504325733911230432344917786020969972434390743662599759566935612821025406595516715865998026691135371621945136674942179808110540548789453214910607761820061771034754 (-926338776462861205863/250000000000000000000:ℚ) true))

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree15_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 true packedTree13_packet2 packedTree14_packet2

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet2,packedTree14OK_packet2⟩

private def packedTree16_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1476103330689086946655390578853687433360398783492879493009777662565227477749591679608777192172566255344860869374488098153554740214063691356791226731509605991068362123554512476315386753255195684781982874349141510436168472036175779086191336549908736 (-187439375931352733991/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1180524185987810254318319165349223514000347856529137070966182454248928679456409594384250233995920705805784945182120451057025471898269434990165911173112169104305528303152631809384076575805600794627459615701751603096886308035526701704724698276925696 (-376530442428630876861/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1342123229252408213388223371403798474084289313778461885926587040701562126873728579735510712152230843473573240814905305552500738495922371391361243738244307194000881545876146309957288856591854680692572937201653884300434141715855701963425805138063616 (-376354443908585643267/100000000000000000000:ℚ) true))

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree17_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2487156334670145623774714750739762443989130236295890162677951400888416637929192964081616322663107656157882151716659402106830868529445810444685974012794806011201539679579647166469154884873199974561229376841777167623843694038048332855147598006309120 (-1871462758008969841089/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2289754117222277288014601303129964679207536753160915737200034216067392342360747252806096170765451865424603853254892995248334561040707954675420796749769925515701038142824222211868869915431865148984912418117206325747912306396725129580206854964920576 (-469507832283057432489/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3256280907842221329789993443392276981975265752440590920084378173851451054015573179419511771890146451950525197088887478184486111600501427683816391420141584724053591178984154727824352002515924150550857263282075649386905536569999564474826871671783680 (-234404848261430232501/62500000000000000000:ℚ) true))

private theorem packedTree17OK_packet2 : packedTree17_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18_packet2 : ClippedChartTree 405 31 4 :=
  .split 2 true packedTree16_packet2 packedTree17_packet2

private theorem packedTree18OK_packet2 : packedTree18_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet2,packedTree17OK_packet2⟩

private def packedTree19_packet2 : ClippedChartTree 405 31 4 :=
  .leaf (decodeClippedLeaf 16 2134962986458992441359583078031107319239352240165353885124053162746062312321575951300940442175820771239062121636479963986640908891587108953757469072563545331157568268794707035463389292915794396467963177323330135348999595816042249338800093858963586 (-1878559991576663536701/500000000000000000000:ℚ) true)

private theorem packedTree19OK_packet2 : packedTree19_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 true packedTree18_packet2 packedTree19_packet2

private theorem packedTree20OK_packet2 : packedTree20_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet2,packedTree19OK_packet2⟩

private def packedTree21_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 true packedTree15_packet2 packedTree20_packet2

private theorem packedTree21OK_packet2 : packedTree21_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet2,packedTree20OK_packet2⟩

private def packedTree22_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2339928086714178202908672994040880312908519164880219950185930831177213784384883600147842593741617499541313913370210347141304901174228747193491081196828558581151121453502780647796721367723748680274957418628430192588219648221836587876314399387767051 (-937965394063714845087/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2377440069830530073224292679976781440472696650890446764693346662681740744953992905516243401594161556352352892952776042142648951157087196274397207540514442342203117261066698716258723378019872248975756763773556386584518553474345797960516783857668357 (-235326303861991559097/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2046619374880365773675999431291803542972841581832137156609801745450416526464826852061380684028566484575539155830558800789007367557306713755434862117491329139725359297169477585803286433867391973849712228591724491761911987055433268721851052226416904 (-939064947531975433419/250000000000000000000:ℚ) true)))

private theorem packedTree22OK_packet2 : packedTree22_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree23_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 false packedTree21_packet2 packedTree22_packet2

private theorem packedTree23OK_packet2 : packedTree23_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet2,packedTree22OK_packet2⟩

private def packedTree24_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1887919329031256143538879881102243154688743992930944549357632280487308771474062119534633338608044163631259841600609875534860501915778735761020369701107555090486243971379208078042390445505597298140884195715282980949351319124223475101616651796045954 (-58235160733893020421/15625000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 779580176803000318598725936374027906228264645535508298624752143431367490118085737117163770119078067547702750746136580846064346391109138134280199757364469440586745360032395008913921503725979995927583318862519013834150819510017890581771642937901312 (-933546890085992530821/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2129150144877129460518993439104254703016164936595850094576511997874350019426940521971481218260535241651253274448438282099721651516203946410567614935724993841688125221685208963297862718881672129640526197681927411054407355838054222924243789829402880 (-1868568925702339344213/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2057758501365942462262352019085433473450714992904952349264743193902565017915972785261365432565583560595356999031712683938258830024065884873608947993949406392092037175863455704170238350163302089498006129329888294210664446371422284850428150714450050 (-937976380463396902671/250000000000000000000:ℚ) true))

private theorem packedTree24OK_packet2 : packedTree24_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree25_packet2 : ClippedChartTree 405 31 4 :=
  .leaf (decodeClippedLeaf 16 2059475489035477537479151400566843582273004056561907225419859401588485409192436550100043977873696130972401950729916475771069059671402706149503473255786681964434452478309261877188622576799543103685095682791071115043898639580556020763049879761948802 (-1871511537003518552091/500000000000000000000:ℚ) true)

private theorem packedTree25OK_packet2 : packedTree25_packet2.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree26_packet2 : ClippedChartTree 405 31 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 865958886019232017348695232327107958625246840143009742653847831826533956624983000420502840938307095471501376879830802827045321838714279216300021296366734483159466626115003683173949791338559925155613803558211679912044003191396148050363741258277120 (-14681191730190119913/3906250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2199792105609382540392543762586259498659880546406232151132954809360380348034958438283754391465127801507057293430657439924700850209978749529053082460851295391756297656175506458594690000383078528498623681381220885565396170126363516852360303121145986 (-937422793869600363711/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1504949447641970296808224902710128709337267866041436510127905190443113099586712914301510992107714266189175984265821803588192837792658233575316145841197910568222977224246174089281278480563349503622360196830460629718251069910896595929025498097266818 (-7332970664229082617/1953125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2952834235424225853269460714512197056145689718772110528405963196145021617303917664996055483028880605114775798586883021775608809250938560356088656131515286089694240473648209354669065708253639411527722376588357835563691213138929111715080974331179138 (-185185019245294718973/50000000000000000000:ℚ) true)))

private theorem packedTree26OK_packet2 : packedTree26_packet2.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree27_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 true packedTree25_packet2 packedTree26_packet2

private theorem packedTree27OK_packet2 : packedTree27_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet2,packedTree26OK_packet2⟩

private def packedTree28_packet2 : ClippedChartTree 405 31 4 :=
  .leaf (decodeClippedLeaf 16 2827257837786692135618439358219542483889170496982770153727254103286635892824075871645571489954686614926620913906418206728982173491679252246149628775227636091069714790185177364926092867833717752865211641726158847669610807501236186027320512087527554 (-1881527048821118968533/500000000000000000000:ℚ) true)

private theorem packedTree28OK_packet2 : packedTree28_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree29_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 false packedTree27_packet2 packedTree28_packet2

private theorem packedTree29OK_packet2 : packedTree29_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet2,packedTree28OK_packet2⟩

private def packedTree30_packet2 : ClippedChartTree 405 31 4 :=
  .split 2 true packedTree24_packet2 packedTree29_packet2

private theorem packedTree30OK_packet2 : packedTree30_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet2,packedTree29OK_packet2⟩

private def packedTree31_packet2 : ClippedChartTree 405 31 4 :=
  .leaf (decodeClippedLeaf 16 3162587647262434115055291856780539312318856894844138063309221583628462074684768087454900626148362022187403164560899712145580947758190886417024159046363146813454370010292607340330469288534654692101861210692355718169988710636228107610562559748018305 (-91064117520162183159/25000000000000000000:ℚ) true)

private theorem packedTree31OK_packet2 : packedTree31_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree32_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 true packedTree30_packet2 packedTree31_packet2

private theorem packedTree32OK_packet2 : packedTree32_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet2,packedTree31OK_packet2⟩

private def packedTree33_packet2 : ClippedChartTree 405 31 4 :=
  .leaf (decodeClippedLeaf 16 1162268751333399136940403936215267275726251387625199214562180312885228340946604065180422245304666613145935235717225186295099190508985520143069453731267309156507664030677407421569340884930378610816240986133378029307973387575486459723248411006918912 (-1882942623578026835361/500000000000000000000:ℚ) true)

private theorem packedTree33OK_packet2 : packedTree33_packet2.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree34_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 815885535823246279858638450631953530461848878942118351942377501716586333111071701287739826330378439592366674246724976114113497396807049818321830523249326017301741343004033439021792156917740525940752441971464478831733247174711810447076799147159808 (-11735291210731298307/3125000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1355624630085489690392272377150202815079567652252875226888225982813597680514250996603180304638215595429333052749162537284998701032661578526008662144576465601636578533283857199633537412753859592491393105436966111390770487312771397756886767792079104 (-234790772392262302959/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2139583347428488095180626571777455598114827966793578878149726554623984136538400591543257045006411224173413852361087679652563076247431682163872616526589281036961805258698862197888857754563222215304500135841345157695790864236309374114209607940940032 (-234926200865599670673/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 943971711580680789770324798139434606880193578737963808520928927540749473114361692070314791931625463340478263821002925702426383476371627753496642547911330421441920166496662231228619080430194679674977540709412268576030422877847476089371988080996608 (-1880420710262948914029/500000000000000000000:ℚ) true)))

private theorem packedTree34OK_packet2 : packedTree34_packet2.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree35_packet2 : ClippedChartTree 405 31 4 :=
  .split 2 true packedTree33_packet2 packedTree34_packet2

private theorem packedTree35OK_packet2 : packedTree35_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK_packet2,packedTree34OK_packet2⟩

private def packedTree36_packet2 : ClippedChartTree 405 31 4 :=
  .leaf (decodeClippedLeaf 16 3079133383313647868686309090454803856365906706212319152929531036752595529548853427492068480583750670910594273652247871687119809446081112052967185907190157407927471713194712221990065373414868303624308612768081320176888658158404027131969956560490626 (-117576871799901780891/31250000000000000000:ℚ) true)

private theorem packedTree36OK_packet2 : packedTree36_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree37_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 true packedTree35_packet2 packedTree36_packet2

private theorem packedTree37OK_packet2 : packedTree37_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet2,packedTree36OK_packet2⟩

private def packedTree38_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1707689280408701272213016878655050179428744469047940533654359128006246820710126106632355757648981427911418746244631690017236092693970953390873698255515237776181416294858508811822194858750857239785443097526462650082763369090528608982477287575748736 (-1866091765493206457361/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1984863819679562906480702368640201449466019031972717477216907343048401368107999563938884617324331069678114617872147833125416782885520356327593550935941193524111022768180490753333188244689530911461191452173051332512939321066066400967221162087305477 (-93612539086440512097/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1492981038955166449697031858293282294945591168968368914644901862353560781376045267002836360057581538105120147937061820189271107399945001984789633740842792035383124247321178789369618510999437727737121865462796353154783361742714921146477886776029445 (-1882550368271883701091/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2404305395792877640889828579033331198718849930206488860219638373554491107626084197368271184552203721656422114752386400423108589882900041000338693525221171700099563626139455708815571415642583339274909521358443102858324133033539045131788616984166664 (-29368886853636472983/7812500000000000000:ℚ) true))

private theorem packedTree38OK_packet2 : packedTree38_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree39_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 false packedTree37_packet2 packedTree38_packet2

private theorem packedTree39OK_packet2 : packedTree39_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK_packet2,packedTree38OK_packet2⟩

private def packedTree40_packet2 : ClippedChartTree 405 31 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1795419330471778128773329018314244270428970760817993616220995392570920984704047315396471260497010524789152968116287489491791569790088486293038745191696001827670874475454366807256294057058996368372188486568833109539890292588643008112938300594880769 (-937666766175974750589/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 706638428311619882197548402836927944588440494838149024869083817605252595934136124041030159435053514490349086074305815564743371583880479793833784382883418510697814296234058155241928264673904241517153335283982389413462634980682763344884701417050371 (-1877734372207915623573/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 483955866722713475788540708963514894290346716198665636609129636551783441055405810695801194001403294896171478207795033204648854664956931883476659794002899646959606224026979524630836436246830955482741802709681762461749559166379360792524809573171456 (-234935909990154835119/62500000000000000000:ℚ) true))

private theorem packedTree40OK_packet2 : packedTree40_packet2.check model_packet2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree41_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1466626597504876171195906475533758359536126515956861052355516990144845673461508357346289370655743458786145647552754211697085192008332722210365762054117750688276601410218949001359118571629605960351585084361344078678677853590741179256050463547834651 (-470335423124741197509/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 780437355267733281687495377775405053790652352563345438732870255821985276864939049237489535496133572214140582980976562790802397844856392893093223029662510310230792809496066960003343177749657971463584697767559352054616004552048333600630882522890370 (-940770908532915386121/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1121173830477423867452005893441053165736849939625273363434323764864999170187929816738652842301766849960231628648130442572782785022989981198317937217687175852064162226109162496991460693555565397121239176975164616172438612900312707816807352418820381 (-939028608113760739761/250000000000000000000:ℚ) true))

private theorem packedTree41OK_packet2 : packedTree41_packet2.check model_packet2 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree42_packet2 : ClippedChartTree 405 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2605750487694649594981241791192439104204003381607244695864101487088431620603622064474232380709567223179965420953051443608604630991209902631349834161735637911874102372601421444514316899781597764073410124229592619320769957248306837144244688424698113 (-14672238181205398161/3906250000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2882520778590517658573200697596620513173296797502491726495462608280894641892931892604501934105868935941520653964016189321605522698201292851723004200700270087063663099994925937865790840699215516867404588266020527631826537161514833315834652681732380 (-939435392403934695327/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2591046057241992365671319133006224117496070916033701191414299952636768122378186027764257185241492462024187457149403856150682774261397494809112129930113929280625905184554670750294813949717676196547449842483858429314515691730333636436394368991965470 (-469988967027949307169/125000000000000000000:ℚ) true)))

private theorem packedTree42OK_packet2 : packedTree42_packet2.check model_packet2 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree43_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 true packedTree41_packet2 packedTree42_packet2

private theorem packedTree43OK_packet2 : packedTree43_packet2.check model_packet2 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK_packet2,packedTree42OK_packet2⟩

private def packedTree44_packet2 : ClippedChartTree 405 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1670202849332031848192722875540888765785006168536121063529777255444431111069251223712374005584233034871571671858924357131214353501436958823471680788560443566526475784679518072392587311577059507616661759113504305409315214725686938949227470961086594 (-235292611225283787933/62500000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 367758291854339803227959285407318065953338514292647918672361327619196457111733587263869717685750829631514238039821245995856265097818242500396791437115253761613869875086182567910681737788819612423012992454353096691446305846882529791017916031393922 (-940527078382984003821/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 510430384526658839738109708930660816357749785019806055258879431944940933882407231611294024371836551095511980633420249360518820987432541408386894847187865301563667098267035960029968795442650970110979280452498768534880209302742611365374938709704834 (-235171969087542894123/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1019359683679398712767797208897130119798660040678772238703991207401731836876692523934709250175630495700930990828276524297061423005804787509841295444792758719668128394108384470837807010416203911154510170432963365645618369953198780491261998354755714 (-468740285235703611381/125000000000000000000:ℚ) true)))

private theorem packedTree44OK_packet2 : packedTree44_packet2.check model_packet2 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree45_packet1 : ClippedChartTree 405 31 4 :=
  .split 2 false packedTree43_packet2 packedTree44_packet2

private theorem packedTree45OK_packet1 : packedTree45_packet1.check model_packet2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK_packet2,packedTree44OK_packet2⟩

private def packedTree46_packet1 : ClippedChartTree 405 31 4 :=
  .split 1 false packedTree40_packet2 packedTree45_packet1

private theorem packedTree46OK_packet1 : packedTree46_packet1.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK_packet2,packedTree45OK_packet1⟩

private def packedTree47_packet1 : ClippedChartTree 405 31 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 801270758908393893312484292066002962578338470360972757466207993532621436683527135300947491259701980954649863430630226162589883320594625494758370292156629453922174418263385512805762247093027564020405442761385876017886729504904905479072108964221184 (-58625177042901806523/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1242493039509671279281436993246193640018182250089353123325359168471799701472583093754751593221202550017579344520259534815956249992817544767954967074948976620945197243624581691082567376669029083923662679282989512740340118107485524165248388552511618 (-466426538089447320771/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 442085450578807496249005328887867636174759151908553370723859625147264483105581475117072181412846946388715698710736282809221046976190751523916937857022748191888999275086281737157634511797063829111832582335393561190353435295632942273188107149402241 (-1868526053639526338661/500000000000000000000:ℚ) true))

private theorem packedTree47OK_packet1 : packedTree47_packet1.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree48_packet1 : ClippedChartTree 405 31 4 :=
  .split 2 true packedTree46_packet1 packedTree47_packet1

private theorem packedTree48OK_packet1 : packedTree48_packet1.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK_packet1,packedTree47OK_packet1⟩

private def packedTree49_packet1 : ClippedChartTree 405 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1746364493433483575848167456676318246530197141373848916240211766249987314521186184344700207676611769911562899558574276527018327903944513785858216637569314062710968678666174420723112324379259875535608662904265340709687290054013489122840626819432709 (-934297002230809400583/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2839707203061398584864364894044946352626353957811026268354545913375985942787815266427761153754876474108718636710556174603567230276172295718823150727751123226098699386674692616923540370522209705273804003698412392591652339143749558753407305658302594 (-235063965849514766229/62500000000000000000:ℚ) true))

private theorem packedTree49OK_packet1 : packedTree49_packet1.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree50_packet1 : ClippedChartTree 405 31 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3072514102689377605159355990506108753021639916490093116521413278717880340774370346204832436810295510248701587031561014311960209578209936317114356209306871452840919664936087196311056446404382842875058649894877433229888778622139895472695390260744322 (-187699267855319066223/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2461023760981335844707079862582768946465614667703261901948947711788241808637231348131497500731233153438143894923604962689404311277559575937628757299489462249060239195846496428211156950400033901466901743705468617128794304235863747134963414012219653 (-1882058356865839390737/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2763971009537082095790680138502042798692370363671806601951316467024978245032852302793568447643966487076632656591805065161032681399876017003394370990109291252480767566119223990284702243927026806027735196246263485991993856843356102810325731571822722 (-1871979992935925732121/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1347087435763030937841736426460615218236143790414837813409867183402409495295689332987802464492234982700126253969014896996650779319922071819008335039429454907329795520222879503832479834455069655856653055833820087161384310688313945594069013314777349 (-1882218207180628653891/500000000000000000000:ℚ) true)))

private theorem packedTree50OK_packet1 : packedTree50_packet1.check model_packet2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree51_packet1 : ClippedChartTree 405 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1654374884494365359440180951004591213358134649985349607023085423577223025021583709759468535687143201723942792977975699994539723581322214853484664108384295935466829595556801489194559855813080590960879025700052636229700359961877430810621267746877570 (-467920395103355300199/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1025811430441043317883667554406052371996586834791110722959896017782686680358162319612118310584139028364192309662324946267898104453225899153352546012095778786796718479326095169440568909116011315939318386625566263590904308718699425851083649915936898 (-1877938056828777979101/500000000000000000000:ℚ) true))

private theorem packedTree51OK_packet1 : packedTree51_packet1.check model_packet2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree52_packet1 : ClippedChartTree 405 31 4 :=
  .split 2 true packedTree50_packet1 packedTree51_packet1

private theorem packedTree52OK_packet1 : packedTree52_packet1.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK_packet1,packedTree51OK_packet1⟩

private def packedTree53_packet1 : ClippedChartTree 405 31 4 :=
  .split 1 false packedTree49_packet1 packedTree52_packet1

private theorem packedTree53OK_packet1 : packedTree53_packet1.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK_packet1,packedTree52OK_packet1⟩

private def packedTree54_packet1 : ClippedChartTree 405 31 4 :=
  .split 0 false packedTree48_packet1 packedTree53_packet1

private theorem packedTree54OK_packet1 : packedTree54_packet1.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK_packet1,packedTree53OK_packet1⟩

private def packedTree55_packet1 : ClippedChartTree 405 31 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2736821251084082428375144095425271407108856438000019873955149032882171829490841704814966304689681070955226099268913081413815945657783302115350992142019013968239095614548972269362215140224063230359418934519531584674262457771436849873859967398391938 (-462869386822710033009/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2754076223104247161960748844203052603857044154879596526282295392909473639400970278480885285787778196524062947729223010948763850551298432011633335910099643179207683113647472110371369623017872107981967402679105998785713737139239421248965408904073346 (-188152986852752968179/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2070371649745156676200346241075344826766925897889290388922976497017881608998859189214441786646230493749853844965816382391529994018554747605691430848362112037596626875575487334870225171614395599746457194579181146969582835224221461807302481313513602 (-933730122909459291/250000000000000000:ℚ) true))

private theorem packedTree55OK_packet1 : packedTree55_packet1.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree56_packet1 : ClippedChartTree 405 31 4 :=
  .leaf (decodeClippedLeaf 16 2718971914136792641709136735520448719753898439500610538025979651715963922553494047805471373492173186221320652643034083151355797599819602074334102356384068923688232760664298592307453366095800489689374642651832004699829694852093364400468117219803266 (-117300515165362495767/31250000000000000000:ℚ) true)

private theorem packedTree56OK_packet1 : packedTree56_packet1.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree57_packet1 : ClippedChartTree 405 31 4 :=
  .split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3227757720744568266607931888038494952924575339284531465661068207758077217694182111030145364704041802883879639240768831152530022380736701868825915345369304211284443816981803840231845600250937020116982063378768510216073108022079048371641582740947072 (-464703173919981603/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1006016778423754838526314073737340638594463614394072220620274921491021166359632824894420087221006892020747654149911799809413542843656489919926181332556118278199767973296302682435246940347040675088945994520618286957572288836701089409079620381987080 (-469353947637034714173/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1698229165166710245764895779481472134014627370606229250522173930472589114579273514581691480155583242323974373024886436780662673193356384433040955701339450408297988370059255920525434728073858256010676501297467565660396384033531987792959013044191362 (-935240501820680270487/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 849744879611606164442660394239362387380055671184244298207647636953850607287347066149621312366344635259099735892876205760989102677493202516839498116217676018230534298735933748154140569540072444757230462936316576715225624579236431598619690280431745 (-931485319190441411019/250000000000000000000:ℚ) true))

private theorem packedTree57OK_packet1 : packedTree57_packet1.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree58_packet1 : ClippedChartTree 405 31 4 :=
  .split 1 false packedTree56_packet1 packedTree57_packet1

private theorem packedTree58OK_packet1 : packedTree58_packet1.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK_packet1,packedTree57OK_packet1⟩

private def packedTree59_packet1 : ClippedChartTree 405 31 4 :=
  .split 0 false packedTree55_packet1 packedTree58_packet1

private theorem packedTree59OK_packet1 : packedTree59_packet1.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK_packet1,packedTree58OK_packet1⟩

private def packedTree60_packet1 : ClippedChartTree 405 31 4 :=
  .split 0 true packedTree54_packet1 packedTree59_packet1

private theorem packedTree60OK_packet1 : packedTree60_packet1.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK_packet1,packedTree59OK_packet1⟩

private def packedTree61_packet1 : ClippedChartTree 405 31 4 :=
  .split 2 true packedTree39_packet2 packedTree60_packet1

private theorem packedTree61OK_packet1 : packedTree61_packet1.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK_packet2,packedTree60OK_packet1⟩

private def packedTree62_packet1 : ClippedChartTree 405 31 4 :=
  .split 1 true packedTree32_packet2 packedTree61_packet1

private theorem packedTree62OK_packet1 : packedTree62_packet1.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet2,packedTree61OK_packet1⟩

private def packedTree63_packet1 : ClippedChartTree 405 31 4 :=
  .split 2 false packedTree23_packet2 packedTree62_packet1

private theorem packedTree63OK_packet1 : packedTree63_packet1.check model_packet2 ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet2,packedTree62OK_packet1⟩

private def packedTree64_packet1 : ClippedChartTree 405 31 4 :=
  .split 1 false packedTree12_packet2 packedTree63_packet1

private theorem packedTree64OK_packet1 : packedTree64_packet1.check model_packet2 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet2,packedTree63OK_packet1⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet2=packedTree64_packet1 from rfl]
  exact packedTree64OK_packet1

private theorem numeric310Collision71S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Collision71S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision71S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000

private theorem exclude_collision310_71 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 71).1 (representativePattern 71).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 71 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,true],![true,false,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision71S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![true,false,true]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 46).1 (representativePattern 46).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 50).1 (representativePattern 50).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 71).1 (representativePattern 71).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.exclude_collision310_46, @HlawkaSchatten.MiddlePrimal.exclude_collision310_50, @HlawkaSchatten.MiddlePrimal.exclude_collision310_71⟩

#print axioms solution
