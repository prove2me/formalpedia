-- Prove2me | solution 1 for Hlawka310.collision_cases_35
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T19:56:32.650354+00:00
-- url     : https://prove2.me/submissions/6f1ee1e8-7081-4831-9228-e462dde016d2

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
import Theorems.hex_40.hex_b9.Thm_Hlawka310_collision_cases_Split35S0
import Theorems.hex_28.hex_c8.Thm_Hlawka310_collision_cases_Split35S1
import Theorems.hex_36.hex_24.Thm_Hlawka310_collision_cases_Split35S2
import Theorems.hex_38.hex_36.Thm_Hlawka310_collision_cases_Split35S3
import Theorems.hex_25.hex_b8.Thm_Hlawka310_collision_cases_Split35S4
import Theorems.hex_0a.hex_e8.Thm_Hlawka310_collision_cases_Split35S5
import Theorems.hex_ec.hex_17.Thm_Hlawka310_collision_cases_Split35S6
import Theorems.hex_ed.hex_98.Thm_Hlawka310_collision_cases_Split35S7
import Theorems.hex_e8.hex_46.Thm_Hlawka310_collision_cases_Split35S8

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

private def gridExponents310SharedP497D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231286377382, 10231286377385), (10464268368632, 10464268368635), (10698932430497, 10698932430500),
  (10935265329161, 10935265329164), (11173254128715, 11173254128718), (11412886180213, 11412886180216), (11654149111283, 11654149111286),
  (11897030816255, 11897030816258), (12141519446778, 12141519446781), (12387603402885, 12387603402888), (12635271324489, 12635271324492),
  (12884512083283, 12884512083286), (13135314775010, 13135314775013), (13387668712091, 13387668712094), (13641563416593, 13641563416596),
  (13896988613501, 13896988613504), (14153934224295, 14153934224298), (14412390360807, 14412390360810), (14672347319340, 14672347319343),
  (14933795575039, 14933795575042), (15196725776498, 15196725776501), (15461128740595, 15461128740598), (15726995447531, 15726995447534),
  (15994317036082, 15994317036085), (16263084799034, 16263084799037), (16533290178799, 16533290178802), (16804924763206, 16804924763209),
  (17077980281458, 17077980281461), (17352448600237, 17352448600240), (17628321719963, 17628321719966), (17905591771192, 17905591771195),
  (18184251011148, 18184251011151), (18464291820382, 18464291820385), (18745706699553, 18745706699556), (19028488266325, 19028488266328),
  (19312629252379, 19312629252382), (19598122500521, 19598122500524), (19884960961900, 19884960961903), (20173137693319, 20173137693322),
  (20462645854639, 20462645854642), (20753478706269, 20753478706272), (21045629606745, 21045629606748), (21339092010383, 21339092010386),
  (21633859465018, 21633859465021), (21929925609809, 21929925609812), (22227284173118, 22227284173121), (22525928970464, 22525928970467),
  (22825853902525, 22825853902528), (23127052953225, 23127052953228), (23429520187862, 23429520187865), (23733249751305, 23733249751308),
  (24038235866241, 24038235866244), (24344472831479, 24344472831482), (24651955020306, 24651955020309), (24960676878882, 24960676878885),
  (25270632924700, 25270632924703), (25581817745074, 25581817745077), (25894225995686, 25894225995689), (26207852399160, 26207852399163),
  (26522691743693, 26522691743696), (26838738881711, 26838738881714), (27155988728572, 27155988728575), (27474436261302, 27474436261305),
  (27794076517364, 27794076517367)
]

private def supportGrid310SharedP497D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP497D160N64[i.val]!⟩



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

private def supportWords_packet0 : Array ℕ := #[1225905512321190421381816020131822012019164062060200429283056223214421259509632198262533893427563987595249015679371893137405938615539192866467871679861350586781706231596312441677850679758229623966961645909373358238395802722401617831867349614463656111418282796821013456852824220089859072401986146241061572307758696196917908836514739639018034287505377600057847945741824212615211176623174278918674894283300888115735569,
  621394521704875676264852772664411873866795393005635625108756396249272799708713920359491519814501684544090919292268257300214894808753471213225445822815392559979759027476935141612952478731861202382636725174521258910794121724322021811852469477095520244297744398390252799343106258161695460319069242876767611652984203562962730322162149475291433977477354326581823809418082665902336930538659358329985654190993230840794954,
  616795205626541526476090791252205441500283813483980984538242703468224248457346983316050180449354222430263599265983122612115604898226543660093035111636929849134762509131298242197167990462556030139675809383505193835140005033348274011309126577916472790348643730412327960083453544922097020542647028452469423078250082224564800959912297853382977851644482650496667807878428897247660103884574252827166492892199605390735519,
  1204491533632838948086750753246475889168734889485890222064321258916178546048209335857219331470922827076454708346053263709467861905010200363611882732810384970542506962553528663041777427626981440955199959816583452459798995977443182331833659226681876553414157032850460876799444886903999077840454411415100571553140031252095611160577846826985282765189419978015725853689407517596267837282833933636106556854271836006491111,
  1209958022809548549195010411306891791426994413195193188234490058939529636943396434307617218263493206040717581195121642449828339009935194348957815297151829286794435492013032129356546004500027711446443509687663647084124563266831120092211851381496981403936882567700655341106342223364983871566949223411726130109552611207798573431722990547622124653317777355887139093087098051115330687469343903495710080295369637046185728,
  652868131848013506804242889284277211779108474332415330488860442643222250154830304182184903626639033528485796183625151407589072853780797807357862887787997762433046154690503635322747891164552396798946757779414537932993728959298455518417373551866230296818250361270875910070166915273305832297833576954265275729741091270614696656755827880424677133103513856114011822039950056304732824817109661385924212751915975448865124,
  1197977201478833771605418588729967758414586614463265071857972687601334035526492630211142300709551646749217208560502144306886970945434695726296222511655839797886032444495051676234802254493318875490139134676577975282177411607990808287507174717397574317129935970140283991190477741238355449656294788836608926341033495103813597597495729067100958702654477736189730865356148701869594316904746506407341005742738457285712802,
  667131383619473100815119254070071645101380287992245766438290860372985357361956730633717525693930282745911115477436821501204364438567555386672567565162095875725831222252023994509411800926580823313751229703141616422365328100587115049586658523000348255190801235584270336344448883617438997607170235535990332035682471902552228274210949965908727542427245733241517937117510665670150590385765362198730276700122033930814719,
  615167018043034712677323183102506802272476633971033014740239050042545329441497552142128708542773361706538149278163330700191776499738333324251191098012796104557752149601941065298085492410483587304468286784165202156455796918773966505408916146708239702839717373027798704955627955548896894933397257078852644363726724318365430183106626770358190302158949786286733156016203913960686089926478378779996374201184604636997986,
  614313139833663485350770637015678266392888238046556672015796545107808648322208882745585548591902911220563323169761236741217482564173948311469802992744530943626272690785667949155640255366250021192373621477449965796847697795726355503928807413547953521246277810531448277719355384673129618206049179448021423180989252839351073418105191333373467813171051450509139294179662714934413657169930750163391235139894073967439930,
  1222237706841774921297516429201775188852623145337241366891360547304543971277332321120843141121935561704379312314212150637045220666917825215842891806883166398742149430096231062140487954032253374741105687207741764232439627660845404694027627389339003483456121597006904962982248038747510315965652018394664710598497949761245274755422036969565110937109363456580053575762460626873089247924268556621023270129871426002129003,
  1045708525866827464091247215848388383609467914730082385618183094894856570612534814100125010646138838219814030377011468087352730284735297333980774297868942013436436209667710518235274767481340725476433628394131911177728093248015081742743383068498885678141435698020469222596063856315481078514702055112483675593792359331460902006800019236814541991163984254498787325003835255175734731097874005550491665176346941678814479,
  1203019845423112167995589138411262307636409564286739959484584878321720277923741188370183495743723352780946009679367292693025025845425098140506685097237947098514237053143371025144783764401817850605098872204896894871604503061759516041215917266421110576306029775203454874009605399413427450507879495792674309788003693220278950447660553545799240288015108382006473233778874071870261732486348868531896803892449323234274298,
  613416446123065547700795478888139208730719384572375892492990061239372722249059853187683280391870603528554387379457884083503731495582342360740042972423029427011447551091518877990319032415351252467342963676356545805048288112664756535887566554790030377637660408422351716574168822543277623692761395747385041958853411095715927839590148585769546535409305579637361942372988069087488250359084095340431184947998661919987459,
  1001870404816240874683151434171208617242722180616889856978454887929068138663160148843102728132055883173059733040751928577450074169603388504847323855569544499129911081435723363183478461652605087242770552402011343054299908199936300917259279984354880177224686148035883001606217572542303064219858864320180236378034128668200985416121964536290087879340666606209958501934454741858214503998420064299970429924162396380734763,
  1185346960265540060447523787200635568028415001444655533564439322674298957302636243753656967514465402741476126286673671910258579180923668272332455467813768142011709990389848929352456578423596767684441541750138610148951685278865501953709606666241167598925100964843472848748140849236415825902703793669431583324888552388524056518480479536530795656411746256505670647947057068071729733574045734421290550828167584052502011,
  1141101797681961109386666662720993557207029546000870310164848577770234929142572902878577175909131082348595823148532615643146709289954259106640092160696122041908486829905807591189606603324218215182603425536192668677718586376800871242899644522352206588293594971295503410631192725911057004463036478547271949820751068540927728825813531279136297046462825020789819755487039563941665499889552160230855797772821538708695500,
  687959494383462995529953216781659585943879526394117281176924026571543493926718302719827561313418838791958336754726130241488560552841049349330724454614563463450933463035365286142877478179300182971092322383370542629252538243625439544035621147292264477195392783351171944764880620393353808648277879956617407189984928717897379477470214910578863180470459624102602396090002557931104211212124813282298532319880424850535509,
  665711537470923230963384606061148392897930662868091547422366966590810237000805860591031857340265621584717961401937120252397602041694736199178571726541283470273676590396782786312536029140037303614147688450394432029003671797257161299875289708909769119422286591883880656713392230430331226671179317338350905851179611498671337469586599244738332962616822525398420919157129816671012085910000782333363604485171305903023186,
  636970972323817512555728214234989825541248501555867454665944528547151066303072937035752972327841915111216464804852243190282011729169936254962334081473623651065470416434734643039267046613615584749714189798984296711137088524404528929293944428299428639976607549780716359242820144600336132112050247254649584682768379912943530329323561956766058093692844810860726548756520325363530279438661718375053048635459611452417320,
  663380859088834818274750860390255698102768981360030791952032464389379108538415268194613008375673114840313367590972445813744223769041734594562381429632829205819989771165741871686573510779337318501243058198972206401584269118842893744538718302146265607166370499041384988476043585363939913915284049945817597077651299241990323682889668006480352427765071485152383548154287889218447872446557011123310636374064995393023379,
  680529551832598921863131380886580268944823995926720990859002711915520754637687044465012482128330218148224372818143358969240231599440940885619917099008865144979414108842766619913427835522687196466999801887514665857907217702603861526045986838371998319707900809659310339162258158078014021113037409224689317856261954497147647602262249182390399448474212975322059643306782476568896240777534693653589867758990829391588094,
  1051905495807091487090683728599946024502825150603253827686850309108440829931281156596809693569722665448545481709689402082437908322057463417281376486494114075295757124563112505274301855053448104429328163710403416423729572840332459308865153224901203307395659985147100320330320044757854775301757994291380121314832201066003473445867904287392182050538266551316876145170358594786966195850711496260736078960390895497241483,
  1067792881889644179827537643835462111951044565072936183595821426064616690669497862969096796472721261301562994726384420272287912798083400801155547185767406488045824233251581367959612490720575948930128718214155440832958039960446574462334565620439311793138504734669879652477791999185228211565717976430397587645183071441897565366516580103855900069413592640998178509598924428648575379969256205444770532154833801579924847,
  1078471760173261683174612510004160893856328382203677798960890816530951505528375200713021279713054193406122314849663564789065386252806592197931577724295011037981800347887141445243335493599423621170130889854408116869826692642870447185359255009312588572961171722967770252127502784966913664950223043033765491842498093644461666233674780223936161900358998391892386071206647711397828098023186322350890079834333998158338325,
  705396888456832764228886250282934023493438479381099035650599808525881984326022942946768102121416145242233422453907441807117273821666393858005644424140839253485329782681058506113320634698208999484159902391229095693539615616467671858543388418825945099185928894598621136952188971057711501652644326988762575655318407157950189693071485917807720294540050588419695129326217752624855263171618897860956112578132956199904559,
  1221558545125703510293455639571462890379414792475932280614943819881784818873055967144702304493406229587986390613310052981656405483625207402897131561453098378476924799317545181423829427060428900633573072012555756922675664692305750240998368567970251498027672773607791653011816621357617948425157782312796512868243686370977701402302288182806578591147259383996160313510441149219242778324815860065107372905716880644243781,
  648493935804338881240180493074410005435281032626719669683348853755683494778776649061732903318986038524667602893887758065683071043043814934836747956086615290402919889055595370031881541208420104577300651369050206674661556419837898762878860362956503884161071226694955260428419702823568742984227310110951306974441796075234610000486353039400085669075638582084498039433302498996241964204466516758614284682716522777878370,
  642446886234751690968768164972529730357414970985374564331968936276323061206994389587779913217486557587563293846387848248229658727742153822541968709911665156266695391298873927044813938509339207953583218620001278698583988143337888224018207405120732655716798667409146828449551644864891401265125462687126963050878683168849932347269309271911916516110882932248698952329198351777477817365092087547963377316695333232494508,
  850870824058261503162840326980066595011743372599109598376637751990940769851557897349295913614424818795993751321760238866260207433361830731228004060412062677140009311870987838036599973924619986635242279401047890985203803662734443469203780160718452961232015696087142391736432577025761192685794508437166948232947834920907097846606810793211331912009696773490779671439370515055362330498950805349670417552149141455859525,
  1185274783148780113897942849201576734301167767386211155668277460369392732419777695535990487513581312211832705354571882893125904109791754648794821986385482123282965818124378108212918547294412959314906021752737450628419043510564300873431047745776093312140867924583764541659913702225631314012083760337185876009426842566037043073628987218593612564173679845629273027922112259423896504578351212412525345077367635949112793,
  1154481711749005757464627839703711560297698412699234576505641274346624337634945799889143698300495896704324485715310012942845020907806128444403245530759443078407463411796710562288146628573110786759837932994702457896746534330645097502408475305785626232847657273856782862950106794859947704321324682637726275933469012819621895776701116986728555740969757620979195979149259275490036188129923839230528295235379379077524689,
  777533205674908241372576022270590964667935580457464258887936960333717912019958977779996404391825568724069887094446932649253348946486250366265201616145990964103959080001379928264010933955520140110138287300148692708513340789865213082067082579560637338181746987678899768921597931827833616446622310099555039973747379797555715987930613395394324259299964489031200830281812679998093162395360834572228677146591225623091098,
  1016432311347951643266690352291792846501139160813594371547089802372166615782218677760853532101824470885491508631475058344486557098560067835655745370415896925386262569539315350736554040024304925764254259729673919415381146531178398016347098948924330489313834660118985902582941640885900906465080000568446704859260230397214768587131910564593193496635026244990212416242628281243688394900157302626050249765956832135935793,
  633338241437096298569086140980437429438658266562773536009105332379283602114376352647549940439596297198300329481880477161011186823042822259333467842484317084074165681208739491415073071619689004944589096926437278355184540907592675819200167952903994035561991414738904842772111043580783383230251086044162213032187265479782089341195378455527770539749729077348916744726926518690713497898386688774966217680062000781726297,
  994715109519941626671439168842036096733938175691476876738008854885212397016843105362268157174233979567200149239734606517338341569431219502645616323072351107062888131043702646367182416141215872512718674762447133703730584874909680219472490801439406383205303983455152198407676180279381314362613880037137519499507905793649639207228323525090590203094337896808620698035822354962718067842940400681407251310980965053459925,
  647781899011719439429604402060263031152758856889153815945527472062420787249494414913680625574333914340364107431463198023475454091607312341846435814701502656710310525159909578043226153923789386546421143954168715366091707706421603125911323023754777133326669103050531962670190538275356203692774230505453790376902627546991238123866031439620046647705284462603227867569769330074004886681587271487905112281248492245643509,
  1187072238108645863151085463301247352943806644160855357312839848629911339167308913141760171096511904638460168807160715983710147014003887639688054643272124009076171857515539412771432639248890317138944049542143827141475893493989850068061180656754010652818930457227109671283863613265801704023988827614222071078434196637886719894252683458621026500492852897257031602639129899571517164000746529533295815871163335359822023,
  779659265589610147383347008384012929799296791341076481952811788679873141568534671836882331507198866970865477853287755935670086783629689609984612754315808797225528379540195769349575804373012212201731621364740210407620825508313646096771458468901884397833990782328387212145619431931636707448567163449654156503457021849709700063851012543452981676071591473916475356026395133416201331579018515889960455731418061293687206,
  766206096408387725636791429916283775424130451839083772034584335554605403927082874283818834216921060955144420730427927487006387206903073440076394125979894349171667329402772765507749264464222091423953909872877795678360549266527141273976634818852266031279447563087203441217435928589014177541463632625338459429588160624007535150667908929496457044101179887249660529291629345383492481693984368927097260031796669441076156,
  1164260062514672939801981007625569339267692590684597876951897734382304717991280817723623003241754119813853636864175302454432722452071268523446094301788021683747435824199894829402984817926637487328296768180309891635710273179216641902435341965271843199495897772539301211259614894837958412671159573661630915360398072055196175069611347068455678289105839929691766336719993139204364258718173063926185492004678635111378123,
  912027838510787214482368896638602721014143925155045961641501729584686820359392490570557526435212839854461755463521989129342612143867170352111147786538956615379396668029975299198781166581244718620415248165863453055517265059598778075651289607588218704395913722718415423656861729589590442100521453275559117712579578277721072034330953366802269796643815212624523279715270134779812222273311362938748084552292138234878287,
  1123655966682038970028276410883199640777863479588649388734134495378258317542696949598758093949301543250111965216417824216762494848722506839705372871465194743268902317009704692178919285217895179918654439379830257954913854859354387066066634945854596613277103564990325748290848514317869853542471133865799416856699810813668664108062212438604555492577564937780009476834975620450824268081734174059467688077813107405862386,
  307113789716046479372657274567817807729540517732881952186273573525855165085985183476651433121019426613364882663304653855792111911282347797943550666053274901873674276468832982610313939675031958421776773836455828349334885488644299067599996672480908039265041097086283283164004303152145752]

private def model_packet0 : ClippedChartReplay 64 699 41 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP497D160N64 (by decide) (497/337:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]





















































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP249D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115319803727, 10115319803730), (10231063560610, 10231063560613), (10347229550057, 10347229550060),
  (10463816071566, 10463816071569), (10580821444338, 10580821444341), (10698244006902, 10698244006905), (10816082116750, 10816082116753),
  (10934334149981, 10934334149984), (11052998500953, 11052998500956), (11172073581951, 11172073581954), (11291557822852, 11291557822855),
  (11411449670808, 11411449670811), (11531747589936, 11531747589939), (11652450061005, 11652450061008), (11773555581151, 11773555581154),
  (11895062663576, 11895062663579), (12016969837274, 12016969837277), (12139275646751, 12139275646754), (12261978651757, 12261978651760),
  (12385077427024, 12385077427027), (12508570562010, 12508570562013), (12632456660648, 12632456660651), (12756734341103, 12756734341106),
  (12881402235532, 12881402235535), (13006458989852, 13006458989855), (13131903263512, 13131903263515), (13257733729272, 13257733729275),
  (13383949072982, 13383949072985), (13510547993376, 13510547993379), (13637529201857, 13637529201860), (13764891422299, 13764891422302),
  (13892633390848, 13892633390851), (14020753855726, 14020753855729), (14149251577042, 14149251577045), (14278125326608, 14278125326611),
  (14407373887755, 14407373887758), (14536996055155, 14536996055158), (14666990634651, 14666990634654), (14797356443081, 14797356443084),
  (14928092308118, 14928092308121), (15059197068099, 15059197068102), (15190669571874, 15190669571877), (15322508678641, 15322508678644),
  (15454713257799, 15454713257802), (15587282188797, 15587282188800), (15720214360984, 15720214360987), (15853508673468, 15853508673471),
  (15987164034973, 15987164034976), (16121179363703, 16121179363706), (16255553587204, 16255553587207), (16390285642232, 16390285642235),
  (16525374474626, 16525374474629), (16660819039173, 16660819039176), (16796618299492, 16796618299495), (16932771227903, 16932771227906),
  (17069276805313, 17069276805316), (17206134021094, 17206134021097), (17343341872969, 17343341872972), (17480899366897, 17480899366900),
  (17618805516965, 17618805516968), (17757059345273, 17757059345276), (17895659881833, 17895659881836), (18034606164457, 18034606164460),
  (18173897238661, 18173897238664), (18313532157556, 18313532157559), (18453509981757, 18453509981760), (18593829779275, 18593829779278),
  (18734490625431, 18734490625434), (18875491602753, 18875491602756), (19016831800891, 19016831800894), (19158510316520, 19158510316523),
  (19300526253254, 19300526253257), (19442878721559, 19442878721562), (19585566838662, 19585566838665), (19728589728473, 19728589728476),
  (19871946521495, 19871946521498), (20015636354748, 20015636354751), (20159658371686, 20159658371689), (20304011722115, 20304011722118),
  (20448695562123, 20448695562126), (20593709053995, 20593709053998), (20739051366145, 20739051366148), (20884721673037, 20884721673040),
  (21030719155117, 21030719155120), (21177042998737, 21177042998740), (21323692396088, 21323692396091), (21470666545132, 21470666545135),
  (21617964649529, 21617964649532), (21765585918576, 21765585918579), (21913529567139, 21913529567142), (22061794815586, 22061794815589),
  (22210380889727, 22210380889730), (22359287020751, 22359287020754), (22508512445162, 22508512445165), (22658056404721, 22658056404724),
  (22807918146385, 22807918146388), (22958096922249, 22958096922252), (23108591989487, 23108591989490), (23259402610297, 23259402610300),
  (23410528051844, 23410528051847), (23561967586206, 23561967586209), (23713720490315, 23713720490318), (23865786045913, 23865786045916),
  (24018163539489, 24018163539492), (24170852262234, 24170852262237), (24323851509988, 24323851509991), (24477160583188, 24477160583191),
  (24630778786824, 24630778786827), (24784705430381, 24784705430384), (24938939827801, 24938939827804), (25093481297429, 25093481297432),
  (25248329161969, 25248329161972), (25403482748438, 25403482748441), (25558941388118, 25558941388121), (25714704416516, 25714704416519),
  (25870771173317, 25870771173320), (26027141002343, 26027141002346), (26183813251505, 26183813251508), (26340787272768, 26340787272771),
  (26498062422105, 26498062422108), (26655638059457, 26655638059460), (26813513548694, 26813513548697), (26971688257573, 26971688257576),
  (27130161557700, 27130161557703), (27288932824494, 27288932824497), (27448001437143, 27448001437146), (27607366778571, 27607366778574),
  (27767028235401, 27767028235404)
]

private def supportGrid310SharedP249D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP249D80N128[i.val]!⟩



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

private def supportWords_packet1 : Array ℕ := #[681891266472725790290965538539772649993730939473523012327893734329194673224510395526997858716664469674799830986503325825883343030650908366939299368583980850064028600705442271625182350571588911389434139284949715409532790231105446363853728824086365291451035413974252558035427325022888803124090497956961896785770337809645024467625204931291428254342173271653264083566188236834333594033139774655594097788035433639480297,
  652336297139375433785551227518955381205006347927081058494147992171749294722362610987033284954276102106427258200461832049858059000372948735655806973040076435213812788222055612833752384338819107273643627661901681340573304444053130910747085522725488310077735659070873010779090693357784464941973009664458266250113801508917135575715253865892864880520690430321241266024021211759869811000216375003816728331996135067179078,
  1193575745470773255851612534547755622227912957903085827554289578251431611254338345658133310994442125570440134496522398529464923482405931421819222437386157866068904975686740790366839939429756847269972965838825629735660496167128194127885931268959114486775481805214019540093446143092977162364519553103470096055569071138168679112224193509009892075439957199828565634606367395081789093380908131519951947793504449640856001,
  613642192340785527626430823582309796024766810313823090637365083723503465508676105477787915396813872545806709010695549569468124856335247193253532417068857850725618204608121083460529937705956448101491951264762867865095152793118921258770624687216375144973680131479765279750959481329670743192792849086191483329311789513720043997604073196681117305624255070615624166955427824620596585912152014508207398878767567014191086,
  1215303098870871568344288658047327825506701908610185089063408528335717186073784397923115806326227609352993005602656838460027730762600954968726652392030515370643155983190124229299056863144543228874995492311476985245183296135892807603794807858342362249850688153848497503874920785320510563313081612196143988004404549074012485734232137384082292046222417870871347014017834838687516697933640661307245592746117172843077468,
  614757088143902805941325714698557247482726309537958076023433366888174863193142095221130387084156795949142610607645473782886198561131841675228260064470783491076246378360344050706789046088205873970822009157507065473899617080971255268351562106160825941358220833632093410382612494558617378883983830683202810728120695989930815647187800180570038099403676936860176886761075871923964903218494837097645368959865332916623849,
  615476890988449167197139276448936965765784712983411667938295824467938257582419406663759563809751411048093086310530803600737077363862096025808836571672793503704485154701109387738654670482351587995075996318587093858529814248749137009474635992310838840286984431504280402641726200533714452025493467071776031398787736188074455099754660986994850773623170447018896691668690350143753381994843023873236035773132984539223262,
  1165999446609121846049719738495975103861800259741890168442629403884470068208715780101480306125084560276286312767996231343731276016621928991539485455846109267680831418560472384147857518936361131714702651282100509269633023515285247446572649062448760705943688868680399869111133093709845752209577194906118481860026309345650285680166107926267956228968921204205773132518681859078896833371092770882474766460184436733165119,
  722919140267231910307437404786548716517311559416535022420817569748000074060232713660439080422025468087716212793980761095972232924287618927278384180895164066720420619103347487455001678948263012020983027497098324029111273776684317746186897538362540886501445412848477342715504585809644456780265201540497263283250552638820496580133439393720814614556666252825036016845298030781079233841804152442691476944675010734913358,
  1203979549680898755697031459031665045089583496053974452471638213450499007183915794243400217028492050530560350547100942889351454214051865053432030010808294377583533672245870434402987478596560870678733557806456536071160867181226859460731545196076712879623479456255675880916621307250243393400755708603580689092546265940613613261345157822403349778215784452433073196760962129716222280296622363876090788610431678818151093,
  1075899226990763458140963098985336844518489560047747130183869688983689852942552082063668360075703798514669255915876013262261187688434228697622924222403401835604722775591469697403104043105779385350306799005155203205089087236163287473637098739785752347657254368767959889539422779502097816666852770383641606585134320443862732068401091014600716448876173688386115355476799787359720258633166383921520629234144600546538508,
  615366383071884273653157164895436538851535589295734833780754204162808841175179887372294831688354245448922484646198140897713556253068575435454945227405556128780632276938589427189676482934226341779167621107377749317458851622486766320568167021090046663059382413041435417027678687912164081181596654828397572848393490227288003585654575676847385812900136839694876863585561314353162530867526744484614453443176108250097433,
  668313670445277815866625550668855844938510829713923718881303467033718726446057898733660533597316428307326089442676583821256856087309693890849373834985456479637151804233084419666370601384292843918726082367656656129060379188842512273773001447470428066158912738800144181164714489116166793271316527666607610632356745737919556979041653879531059129185484970960247044718220712304794151878473183217190779549216337029890134,
  647500164185500917682616531584378113646257460496998695840235239286492228316082105595881858913031480460854109117694494653975931003108933208710771863112585513511217656268159199414251243200033223549432280383573466538339136675275731000599521695738580471194946626749057071457279292858800201716948129540031187383825634268543354244591002619643747212510279683107936863603971031799498849371262110775031988795689626311698602,
  627384865315648029571099254548508027986091973628544363065618287398702186484133281949213189029111579768377055308582513795411022733426389144154431475477543156095345423943564023285648555108132785407671507745614785585641008475071573220180697183189702698482244807746152287506515732660766952272832813212087858201436962525507770146909362664093694566694555743348100791575163584280071254226930155010440664720547382536248163,
  687869039813379063992656635979173550778549395908454484129569394269594401106063459042119313149730378761734001489584005715259990561732783315504327714094668861084924973591379688469063801672300989794366057118982164809889498985652187151432314808412768888092548851263948271948909777484153137299103827410706669478917712108743752117471137745216936616192958239279824362099007590301626837949483259075766481061767799690621136,
  661136740507448533717552065063003367434472264573334369833122015862499891934152283620272025079626094714688174173576707105224705581467178104940582261878624168572172169261689065713422801266455069282836827654793085763654773739638469199253252223082657828945385600042514861476611587971275643268651956805900777560932931505348718647632792894480341537436061230685771350921041964672998646602907707910756154632673010251557572,
  686776495228874236767075890849049873961301318336311729379531569688060484230091863500053621186699836112339280421018591730158706726112911359669318247570551319384558336420649741208942476241432012489728836540052448225474292578350457625569641495656827032105203885155935900432291124263880771725369959476190580829740340940354747243442837289315412784198773449135524657392347783948270983737948117240981898244799414202809450,
  646767398080071747346534235785496270167298637329301927858063117891065766248046696863768785075394059738613507908707179142659631237954762353199771397655031699697361142108332787963209048128066181710388781401139144682219822251570575267227415678862140553141099950758615346073775751464551081656460699984549425272444262904351172087026712301582658369211302758498534691323243404047116838283553660931516711894120624810948477,
  1175069232329824512677760923698737046629105059548923182304909966002190414649571403432873279446628243642024267379193854957655742058739599944205609316629533432319640108957750881217550943881430206042392051634840403649381893374119444855860240848195441091007406290058229712024464507609644071658624153109693264646005143854912059889025122797935919070269471447863383952727076742549313190992728940558575070259140615526232587,
  619642279676713137526521876784660589874693616369593647887070498497255319742908408628835496061469716865269281127847483380174776243877943132931644896563263259630815291582586200451304321209973226943602129821649330025206030685321891213901722417421376972364193882936533618682589541362512214964090764347343932012977620346600325980020974750259873095084823984120563784510565991351814154431834957996060644837183570849545360,
  1050012247504083734050825930867790881708986769302999626876410832136490272462947763951177317420806316054837533308496665907373625356475916657436234746245354733364060805278587355618393690455448411659480085481942089080610096608750567264674154036609134895273004764118561253375993785356793856485391558120138650627967484926515609749398489424707062428617593938591541699368613953801758985826462715390613099950841994613352755,
  661186504825095438461360166670156314009980013361245501595573548526031601982789671714588252263857920758977442165546631506126012843734129372082545397705939453188766961277257004181023801207609847816992811460091921810903918829958374601990575394123669665402184951686375141121564900829652952361401818154631289439600814563069824530853434520703625779406983676328237660013698796490700358638261277844371593674299109613653558,
  757525538876551422761868211602658817568902828254801479680860588222406794233631636711309270022414814025808064010463170355465503026520549340414252492512983544513559078704085672348717687847856290559321632840688649761519180618286095137794175794052195821579410480700491716767425405305034721909589113278702766169087265336299640836957396324147984760325123884819806478567582610929863334866482970225188474648390307685170379,
  642209067033719774636009935449585937783542880237187386294028727172733602650387151602353233106381819888185251735850359665413965828143575449704498098454923780517538098009567559237221846530306798068098212375423634608440476871069102478185004214523765770696171981615525764650464527218996809078013297689056963061859014737665954339982004407892862164321894226435181760387060081830028768904604316409847232107333464150916046,
  828223817457479868413790637691230473076239140036050320816533299018395521517652960343430239840069671806905513425810319376826659423783965541219138785865177731564721254981245514558748651099520687723181831652471806500220422902126582712508306583632869690792069425326498998099029889595466809866451028183139920982004088403454237412236098577224065800128632719802584462235813563375895481760696482642534642296359505565658638,
  653621056489471205443068453836944708422146427221164216514712375594390191646365940777266746709572949098286092917433412414552742217180356373820409885679553875005429577248960276285019806574219979740000232075886219287932459203035220115819127723565499016214481769953514644178128941022685208367495320048436362743227067790075848405895832249026931548570094043771944132811246459739376740430222613905468618770502606836608514,
  1078574833891624745962766977740557355659930286956324936186407765243394639216495479132629379288252579457947358632687013068192477014843209085381090477935863695526368139269405595626791833323991116690680432234147542745296130396932494083062570565191023932645274166077697060954953149952793664615163066218350289880019476494418067442526236951054066528591033558081889956526551557607058397623172683997027119716791509970554674,
  762784104980995048330967671998406921200647187559157359743062990672316475544031650354638417205039992979550623038363857479326975037102598231324166151331522542659519744125303652435095027603451641340971547265036530285144642774596904625428751185281898887767558163178827119298494239357968813371308514064591036254443019811162975522916256435878979144919782983984610546643524516442282638094094729844466921515919604637945509,
  1222395325062447810694208438767783760197688318593629808296463858989074493840396020486529065894982169444962745133443027743341808596148522486903597322381899057867667268936235014402227816743858052977147164120543296569548763257784409848898187317583913963061898515757635054642268118523823357162451604148546443437610610944424529614887924624494293296152891078052055230239569419477834593014309953343295025970823911322122206,
  756439819978088318991357176480288939653788409880641688910308350190905843800459080731222734746860793316216992087689703756098531348751033260696539616924206835686007516016139901496657564285420301566216539825859914925447848441126306646611759210260676239555536977763713303068894283386977106395175156749617149217569941909953195861323754197559123968067708701087815295241340828558636444774661675296391414245476674982877653,
  1100549781849095188834660866295220032501962428537430421630366348013672520218472738490589299749505468363483787503161522730233023066153347987193800275037666209518979201012070788615632845062002433261094406842629626143928074104615872293579070233066184298322991802036968456467898323642862364848792586239828625871793916150066021177848638842012969932798669133093805833230435294590256756452492648424130971380788168209353550,
  1102178769784166129768481546269230703614346651431205570756674290127214416178060918672198042222505881454338329732964214289813634715699712385025644606122753387331308929067356721486998839755449245580838664888942266717554783439479061296834754696255698250925227255940127092740042773385339805873955095988949720515052065654331148339483032033631013104417261132284058229392018223109130843625812709768981419113426254036436745,
  757456919078733226340424967258864605288922083481039046610510433691299513354707930158506577674898804075745376950111274302394230276695034634189558198707493044194889126849764493088805917533320454589102612442775779731977718385734382638427974927093398394674527851266223134288823094771364245494104483130138061166312185178019933910094874092174911738599842168092202860952733180055742813707853982346276622364112375857108769,
  767729996787602383728049757914464735103998080823559227858122558782122128712802338444344209622919362688657371330923032985992796674068648576760775803172806614519717319571022090112414423836518039172753826972177893873447399574002286960003913181068971710079589099274226017709390183499829714169971553726149182060790562119100929019498713385469826042839458045093529188560495429017099488879474736131501559277447183614170506,
  742268730579468690896730368669054755048072798989743978704827651440585117157848699130879792630720842206992525731255162996437623669909646495832864345874524443611787063276092909665073970734508138894826941080882932359232998706911298692854580593088168870206631339770007046815258639162403288097653763535443324479762446283992349686564456279429204256550434732500295624101821017530184587331379519034984572413905007929224552,
  850857559605378919948767949534924061324328273348335445411624661502499995099887131394745812512683038544845497436140080879903397533007566156701869791982842553527556277715067086716483032746230513611710623647290668099086248390011591383763205681469773820781116150295572916028534718809615244302239997692370340952739705467643770615699007712930930655114282281884102260698299124933752847832480851673195596991606227083480337,
  1094843981109230248455802866482678687835865237382730830313098010621859204525953229223471462270010568561916639203145776918585477976100028764856873134696307988072805467010933602167432432745922165571750643881507291384113740497081705092154225140183147301432373549276461052311562625159349504176620679876082288428792131721786510187317555990947707045413426802164535276534987958496574762794195074200475763413016735407629652,
  1149592157877804851364123519320992923495033618796750811226238244432790664317757627655300472649787960181070835419904997644440657970321890225298949580152345669475808294932409393074619572731333201591806332441777438243827373081081349433714555734998210093249391584876951848827217698991661956471177353685617880210234335612444332675698459526328207996398323055433966177465114476011766679095972447454002032001082201287372034,
  19985481872701282873074686737629526753135737473912542240575422170016101602593259603437547108819431901464618986960856301783222899287989447415870482576338018098620207749434780151245537009139720675167504813519558401023533942016428132411993509474075055456538500639124721523215338580122814394529932078776155215595872]

private def model_packet1 : ClippedChartReplay 128 636 38 4 where
  core := ⟨⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N128 (by decide) (249/169:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43215502019/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(566573564039/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4863209435053/5000000000000:ℚ),(158398315957/1250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(168649275927/200000000000:ℚ),(2033783241261/5000000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1799713160299/2500000000000:ℚ),(1325294409419/2500000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7977887488309/10000000000000:ℚ),(265869644961/625000000000:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8501519147459/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(217870836087/312500000000:ℚ),(1325294409419/2500000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807880855761/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10695443758049/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4865904711959/5000000000000:ℚ),(613479209/4882812500:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(613479209/4882812500:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443126843721/5000000000000:ℚ),(380210082747/1250000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(179249147477/250000000000:ℚ),(333129023737/625000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(179249147477/250000000000:ℚ),(333129023737/625000000000:ℚ),(4286596171/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8666489486559/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1851644493951/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8762525933117/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(4286596171/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1030764494937/1250000000000:ℚ),(265869644961/625000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(871467309063/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825740924359/1000000000000:ℚ),(2033783241261/5000000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575539308923/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(13762763673/19531250000:ℚ),(1149300114953/2500000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2880897962139/5000000000000:ℚ),(1149300114953/2500000000000:ℚ),(970992128227/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3788084488933/5000000000000:ℚ),(2033783241261/5000000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(1149300114953/2500000000000:ℚ),(17370548801/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2500030278871/10000000000000:ℚ),(871467309063/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061018399277/5000000000000:ℚ),(1273363075767/2500000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]




































































































































































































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

private def supportWords_packet2 : Array ℕ := #[678967236495661103868901678955223248570717815132880717304599359581967381012386514220981268402401079230232636276466833066456581690328822983093099171949021157836053337393974694743268942587311711018658274117149053681128517654926997672510937893542777088969937904593179272670606691517814804358738824856437619548177961860445414881691422735381872599306314774487427944355976175782789554312123462603067212267641820688815371,
  655707389666315979230850189502844617771344766217654303314057959211297790381310740958064605872592561389240996054269055207102342966580664263212216943462016084529213846797500746357274229561591268373034323113285132331648972819891662832657244381889184468402726613110806743975498060461783519691003505001578652865494144410073072090703631995212776685223122208509577210840563939669539749753064960494718286915234230599987413,
  1204914488416364702121573847718678653942011529647880972534692220672173385708990144453294055959432815672783079385867709805392982749517164346262117250782920297877794988001423109404803638255677454169948851467143393324293158794826574660782536691340892875739686320252254492089535382964344209182202745427772592089813262534058794344942493601786018974872967566422148454936000187822214207557245295736857185381842826091030402,
  1176998427498735745443084390699506253475329361428241996701383651713181995991043238525030446312657382276764365640783743962945143281891616110726388078718030110939353089076621053661585882499281790333406924021037764281047631462700293992980092044897275742414901572878275948095188016333735227826308486007503373972762843490585481283586744848054363589972792735745475531761075760650286804760878324569799373040185446645892473,
  672546591206460364715946042094607118099730238929691554574612125980283228506388859278865795747951948169670361848112484997100912619766854756709479203062090929789798436106637932641758768465778937307657988489711031148448740510903920787483304889710776155374531393172998887691142869907796366452783635449443196991059462424570007577151230153149924513471087659725424269490935406858911079238116069424283807675529196838619038,
  1046068728290063284414849254976030546193710574343327354804657781788209204801613015217664457983257747810142790965203414281427790578350718804688852048478869541099437403205979477096153233475270695238146643670595327972849661195581138360785466758529616897653013235100396112461848432721943718968062724245620175856708726341934844973411856011502638056361470716295729931304961987116368104910783467134482379668023515965515538,
  1222666590379191332546143139888448643750027134068134593389653417312522920857886770101319586636760982411686790255300052912094599994667648136880077735779115022171117173157757293277195658716465310278037035945122892615016398124388248942155878313143791611945179937668635266188934782571911607299392215457465002163761845293525573513038363774723315196306948603952424041684340160448130760019854183836507090929532142206422924,
  1171913440957019679723818400135305769702762364340746617442141203875238513882522977293397016765133723798913765110126141114328342418372884670004637356881070115496170316732779754788418853252429011428645032277701057812739508688216006935506681552110878599517775514933406402676312064067981909952901607879030640109475689782302718743432743997821951860414625610758822933826909880101360120509079909331771626218653147680615249,
  1155762163878336963929459511327270105635564494202044913743114816867291902451534316258954767292263233682562148321295012482976515498634252318656865806986576748021131688625596063246275641359638248917307773794666335645570161781952641175976091489471457784461825949144086250247444776166378375183135385780264632291441810116693377752714667629205624866487360664025726294026993222869024157416300044568142860813022444333291271,
  1188060560815538406594376774528014354473005846836510370018941139826872819599926969540529755839460966539163896821391411491636033961852657673847068262659745644560198625040323606119260068307737628385866729007426821050130057014421873493647510319188248385310274407597799660751408816705068247188692982085809609321920858175500174109294585832010709487910017788462295300475564674408915661182839488905761603523836777624390661,
  616578122763775008075563645332676240695190595662176452455747628838764333670959793882588875509287071291311291545426786982524745726959372149096237982482700116200330263140529206348976487628554569764427158840021308395086076893458696787758897302642002905841998368102278329306730323364132379392482975061058712182454561537212131559660973406149946296563652696340347862975722632121125128320927218101697168085475954680545272,
  1065604769215830157643519029332068442545081772555032807792036495431635556677355893791334581937963077670496810805124486628891304265027917793434930519486642327359702122225482373887080879056422776173748766312455835135368123856632675646886493709968929235900277195620802156024363142266957665827421512226264242660108600477096863280712285428007474561704582399290633481584711440799696153094054252374793738374622604384160420,
  1223046501989162994119590254470243513684782850457865465539459182057707205215788031720003452733530311883459768594625259334775175017131230855844802270035985757966495180712635009805686131021186010760517662777500165374496512786592248314815591807077653779847668196290162872196159090957014733523748415273491054692824957823364013264256986495919637078429551813448219029572488561086143078767426686369523587757263043300546023,
  613816091596805128398512024941541741993848570229858908390245073497997617104433796566281223546716850685108904297710529644810017824210359026786553583412235311683036534518058453391494857269717848687170219125671565794822601984775580609171692326752984938126352902788224712444752701764027945992975065106439479085133719214018074889957465712121280659587602032933979105032475243731726750859875587891982725762866595772007716,
  1181772416835482075543103602517932579766031761125753233413193787144362837291438579049822298006856114673706414246604340970266497892603861094027431455112388215373900151949230860154884533044875899353547793312619175839575010624708421971681190895813784616861424136149853210471317044589420417058561579296082329229967653302150131581410989204787237754116744624211482174185645883417348375770138780998795642589698560545610844,
  617505283788630371471865079984235994338925326360869464256430499685981219526829441907092715034814182695230311001812910756582289870115520754919825049773326959874644699471867585556014314339459517767572007752124376205412965519973775995444354147203054157594758826056086510148295621609943032774791359194206031292012407542746201693799009990048443102129867015724434281820790257781958367523621529487482455152756766409164364,
  1200593699033740451822697073967744751466851878406239221865399554357099212901760814136866818485228143218493326560705043832698660490230385167853515325010273435108891767566594151759387820655600700213617926503278858780243888604600525264838384060072146692650405111347075901884704640517930419966296617641574232970562776927339442948414892799527949402347653747489420372159172179354761983492274962552101174218004924218415663,
  1072539887251710541624038498266612136105372634702830147694654294219859453447827101028849249504798822237473767673825145169328867159267833486417128164896668954794920875557652083377553125328277002339922810975681561656350231803658591360713801642044375197313705245392469733554291628490294092156641565649123464726754981764065902651887873781502373296456635558926581891923369016535532660170699848603563669840641443632670155,
  1137730064852196881830840199095466256238989552563913331580818258776809964668923667546154310862430826086869198780617304750195149968092775900088388668607851245294471110890775424723554966246482293015854140895844223879503803128630968499453435723736016328045115004751383182951727732114090332669071295996427734689342941397127698748235876911436113637496111698565512051748388066828721617743675175209914297207622465784087147,
  1048266639760347086727119016287424014673686432822772497280724221657081753489395007829840998682640271581697488963065948942323473173901340136294145374487794911150514553848328875258657973754196314169472139643517282348129822298442451960060302809144597176111190397269038325532040665908151877581678215576672410110008429171291154257813143642506121247730308113086900016862473991739230239711196597898878991207461439797704964,
  647598175764526913808191437893618127350500408861831196416796419176201597227046967430439971710855081040371685622740427886127863726769530198268215992805854695438133273573274933733821191121067504275871971836240636326843050769682982972154469928587582190494201520874481473364984716605594685017783143348930663089626113332963680426473697272151517428713565504333789621752984359939699016978451780217956023101830727655984108,
  757189278635521074439758314140681079989946836167526270007341620674237364563773018117554286266780329184746822008118179564127125549770485330929387619074497629701705646216492056729248893935760789776332778640808118356198735125732961750633509771815652291251542061084974715750217424951378027322340460336213770756741432780388823495652774758484191584220770731384818247737886108979051323226179331214462586926053165607061081,
  1067523023169415785106159603718672840726432709501862812303184169028942668640112197335708164618035576223199326819713185017540064327180571067252463897911202339072337199769300257434484526432581551907311133533936034264844509831482938073285605023286099799739628152773215502040965902682689077932985208672666307050524650144908238005473630330435001234025810872241783191915309881238252936421035867718694646402782780992257093,
  1228721676248491847179590799675985008547928764176396781393585075374073129910649061100780795183107848664206813337364328859911186011163158821488751834699225544174131440748141147039461233824048530046448664828350653279553954005390250798145596026499243258646907422071260828152935546604402187471015161402588544214536581147358845461311953188216138057135562079369407174261998050406526091000047854788253956810514094162376736,
  1187463226901366100008193313989757499901298370325170230744001357762524269828382826844203462238096163512681787160632097168032262916981573184689730374848125810922305941577634972625665315478910846476303810558708910208796729567762976237770821683406716627390491881665911352464814426999839815192418060707362251938265554654428256444601210689586719776325947287685575842293921320896917151728953720578670212412470900764675393,
  817547358983641248811290281229338249859999760889122962302336629616144861454713577842433089835976872588395724055559051378374117093819648466531751598825019005167620115165781316564643565110271551987179037712869410342069693982531901613748399934263501884683825529243519608497044824033874949492463281137318540710748449856106991731234674539014185648770595462584715143612626338408507125997539957724242817419972612240751728,
  641227227409530019531243866888632138715648568863786341174427901913274143565150384141334205351138995748797991122862494040698740700917807108790107327875818162052437310182967106773545491785485329375173199393403017720397158918961731272044159314212167668921845181732452051546008189084548759822928843222101308553207226259535513955973767891882244723525241947292252921135951418371335461115836415166533353080452420346474932,
  653234288030622886609991212754968983688573233695055685950312768174496279876283122500532895072895623938920548717362315306221108580524149286603628506876977337878496724851608851057435608249865946048890948351335540402384113153886403878263331897570571436036059394493379460218262563693562015435523693933610397168236722508954296090249978248883706929885526360085140612271969147655591742622576142726831870605245342029372425,
  635616101576858754008863870868358306269566063068390750994825773822719662952806775886214315860314146743587947992012080949209219726516982579631021709220234815027670650175784511305709434693808069990497099528075904103840235564909250494449084898304439558195525286691131389337505023722400036296961701878162420581870012738438978763629044607666024318594421005376508712267557869828788004589852514334505013966824409509494928,
  1228624469704649642896970979637994990508937631455638803205323950273791972648968649211266608516114950176488375162953290572536358659441461459022176052864672867384946160319390131860352157281821828559916588489297772592820395067192149932464670605930681383078086870279637578767266443264466798350578594595378648382219671326952381247662640213920121251939362124001926198244613499808036021429359571026492097819923614871802632,
  656262031104978025306074438765214451315052740874739296713964057067870428798394530325578540604513125716831466035529585849076940424849468034351891366662888728812823409938095349394268276632087591303568678301184775554653111509377164297016968864347454297193329300479170689448611367427904209476948278458680635987326811840741730429605316585559316275308860296205967332987407222103279785890787063275034382276687114532518377,
  633061041345781145402059346413316788914697276194534420676707239418015336694844341685949865064960877372748508411934699585796415932987869337248704057041371175527103397277039836238724057259827530042066687332675300773505633974037162305606066290572194020993466676796832625594843240734464326265422264934344230513004435422102382923700637881356075345699408872264756538506733351154407135465895013947189888469463790696883566,
  761077111068954407012896841307990909368104372535058341926083086888482400791054298848143839824343066537534649546194367161982725495048147181398659451011201453528338628971387876111948146646845860531223170109032435345017384192977260217223061912770432550250175089139820034907544170436127293227869656902869860063538982495615086609019804004050984131170515427061955800676236790680272889449071562874652792236294247731381913,
  1108845643431965856998373471503517333986085928102106406122085857423624914610196298912446100682897494005121985419852469627656060134516379506329832293267394898710727549316358535905762466061322080332688283351955582186574664754995419649203785191895344184557235535619905116984437724123856683465691812358438273197065683851890987085995972105591103396546243545040314452012690594479091163632202110557981764587364028004327544,
  1042973557887460772656361725652853390502533440725009877242354097413923885296783191131670175001341876792523612885667004305845238833519387313537020781758262466531413544622487820614684199230210759968218818701996982900452737094143310344615105761390140370276005290931179731947653296151991889715441220407235107622405759577127853635310835703298680642213209111366970125068477049119483102465135534050054643034163003701687795,
  853472927345921218914095953102127251692326177884427128320176851695472951640331874045078549398023819042919796256530927983983509393933936475119830635838855385397328298049561307418716137080887503630653236771435297495146363214506115943098317574779314445226725668822501441104562618245335098495170448684701061097401735997614748882883134972912131996241693396103747548868526451501578327643963666944279297426241016982981007,
  861508840533023782391372064660933518553171808249590443204530603630303688749765291715968556622475724800400255231236467663812430122637847602621050337496422500320982847197385887064786094800714034686526575367399440846378084511752291355133447479471859125837622948389313673294856044841169703252261314081398589495339179203616437868750225685821004862279980901247030930337075840881324015895609115506213732084480523094471917,
  306529311940195399910445952553298038373962634967517137296665778068886133015539202902519561165635241840576336471103493908746405831502854968498876434794842519957030465740227014815723615849549072655921116408925872641985951815757001136216469688103806140838285398497391009597523489832719083]

private def model_packet2 : ClippedChartReplay 64 603 35 4 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP499D160N64 (by decide) (499/339:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(563687700909/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7198023049541/10000000000000:ℚ),(82756365889/156250000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498755287857/625000000000:ℚ),(2123706918363/5000000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8504581395797/10000000000000:ℚ),(799605064139/2500000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972143138451/10000000000000:ℚ),(82756365889/156250000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807740894969/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2138239963299/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432649032099/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9733058154889/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443753972301/5000000000000:ℚ),(75855295123/250000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8668789847433/10000000000000:ℚ),(75855295123/250000000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7405079402681/10000000000000:ℚ),(1272337765939/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70114812847/80000000000:ℚ),(799605064139/2500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4129266604647/5000000000000:ℚ),(2030890717169/5000000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8247016629711/10000000000000:ℚ),(2123706918363/5000000000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575641617783/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3523422575801/5000000000000:ℚ),(574145659597/1250000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5760797527981/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(19394451877/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(189455724851/250000000000:ℚ),(2030890717169/5000000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]




















































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25D8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230621873470, 10230621873473), (10462919516934, 10462919516937), (10696879439305, 10696879439308),
  (10932488458581, 10932488458584), (11169733690306, 11169733690309), (11408602536622, 11408602536625), (11649082675876, 11649082675879),
  (11891162052746, 11891162052749), (12134828868853, 12134828868856), (12380071573829, 12380071573832), (12626878856810, 12626878856813),
  (12875239638332, 12875239638335), (13125143062605, 13125143062608), (13376578490144, 13376578490147), (13629535490730, 13629535490733),
  (13884003836689, 13884003836692), (14139973496469, 14139973496472), (14397434628498, 14397434628501), (14656377575305, 14656377575308),
  (14916792857893, 14916792857896), (15178671170351, 15178671170354), (15442003374686, 15442003374689), (15706780495871, 15706780495874),
  (15972993717095, 15972993717098), (16240634375199, 16240634375202), (16509693956304, 16509693956307), (16780164091596, 16780164091599),
  (17052036553289, 17052036553292), (17325303250736, 17325303250739), (17599956226686, 17599956226689), (17875987653691, 17875987653694),
  (18153389830635, 18153389830638), (18432155179402, 18432155179405), (18712276241657, 18712276241660), (18993745675749, 18993745675752),
  (19276556253721, 19276556253724), (19560700858429, 19560700858432), (19846172480757, 19846172480760), (20132964216934, 20132964216937),
  (20421069265943, 20421069265946), (20710480927011, 20710480927014), (21001192597192, 21001192597195), (21293197769026, 21293197769029),
  (21586490028278, 21586490028281), (21881063051749, 21881063051752), (22176910605158, 22176910605161), (22474026541092, 22474026541095),
  (22772404797026, 22772404797029), (23072039393399, 23072039393402), (23372924431751, 23372924431754), (23675054092926, 23675054092929),
  (23978422635315, 23978422635318), (24283024393171, 24283024393174), (24588853774960, 24588853774963), (24895905261766, 24895905261769),
  (25204173405748, 25204173405751), (25513652828638, 25513652828641), (25824338220281, 25824338220284), (26136224337224, 26136224337227),
  (26449306001338, 26449306001341), (26763578098485, 26763578098488), (27079035577221, 27079035577224), (27395673447532, 27395673447535),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25D8N64[i.val]!⟩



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

private def supportWords_packet3 : Array ℕ := #[1123365999714706811354868238432534717412263954268864718761494912682191292260066198802771571150761134902242102496822629003140873851032647017635556432579302026596100019851580655348972243381178807864468785213462334133646639892060949375959140347289293201849142402275840285782119230076905002463644022850409892764779628764303294373187869866140437472304395106990511676567280559205290165573789258839648918533053824701141516,
  704442246234031643732045778786627347247802980452305714712743783274103943330555707894917682968705626356666316715185796242645871171982926547700916971869111968110022930935838498180081763587060313657927718151423940502306794832102025870912520544674150566819500751810808052338154765692654001474721683811492714634897639630437079666907617977588249494444987780229285115362845487242901211797568175973512484648708362599234732,
  620778088003311488379682318523565983693330403741626843465349127987470190982804167449389651210301387967544903442690853442601628780679516161760032658005662174467296518124675459755561553985951446552599617958878827906522927101674206836585708346946433295278543336824895865377723016563145846337105826009016558302493947757988181641662075593461182155023064403096533248391696635635227058866594030159693006372991576418407164,
  1190999077685557730667591594053725116782637422802125942019784288243247969301694006475418886726232850451967123493073366121009485488072962598957143366546620535078188700129132454502585168017842104410299807465550830956846143562105308065632303837465888242022285263049905366369602416433797502984695818875252602882976908417967598768418173162800150358579634840394987411284761436483687057117202936394033943862052432701762837,
  615227927264605672275010744072467868761434190075185252651705298556096827777500975661438132630865256726723422197788388921233616586743640638445779809447861522658760628587890489962778246297892309175965971307639111833861755573418323166898142670219507944964199140501854312706689414045793765380073185261994208705797229931195990205485564995640924431977049155038691762927813384426143814347375900884591383662630711883716409,
  1075076251960806188687799766212427660921585796814639410384221156963546422176484574034384428143851391143148237111793580849932385606529172895669256524361386111387376437311230567363160407290282544226821949894564088601329153071844652732006787808453505303427803918640770612030379633758324110361711956482958606512332441861856861224608629641088130824746255482450314244884636724167803540439781126185988233235457546491640391,
  613720550068653368655734916539014369395272667590665664201925945557961991834513235529335299047348970935689128474295339535100140298565399646079797183726662331662547364727697310612835554677641584968686792538160853753543560607277644292143800298777859784518681750688649149717466644191130390562618596074087943962979552835671740417766023037237984873205198448087372380878697735668762362093504815592237867327598565051513914,
  1183932009545885076532621125021748642028999486563139479951339487514202202071255756598088211367653204068535943302894732953329420314183764444286065403482177797719269994295536492590029709337485992745809068797060045843180975405211916365012161857532856681173811078148185621590824552009101203085639232496423404290127700576364835379706183478002972043147821176246650230342751847722007879376730272533341403372949533439740887,
  1172881107674715493258577638160406092642908999770572322466347364481701355634305318900563966817228882864656069353999652506460099823247364635858819865843386224438550197071905964355515365722767160399162257096344793086206783536997282887356968739630085972902479777192912983894583279946921168296470823612909147399188420507800502893059630217681705398249311838623300530890755791391164435713755769739498756958045275983688461,
  1116628735450162136348622120273924729579010338922436268665207962067482294957153244379432738418485273944149479632872530033372213166978401122253296090579860379574351239744188197771867268858492884933559040705352380989589094273221358551977857355530067767052750058649818109108383119638310994632135518250879727575476528221932504994806176088371317031539108002264068745368780325687304056630842366378751534221901251291402685,
  667607580413748895621724881167723972813359520355719613378278254568839273227532679153888960650034598695921354296427218006698071277460143137052818873021844821390488973085067601392159850666138324596994941462759586048775655767138129482662238685687866392110929157845290556002152741969654613219951521338763893646292108310073575363542668938151548468331058140427944812976917689747663955676867874096725710386043416657468165,
  614326330767961829529543916774186081970229359122026430953165937225769779058631808046692444544557296750745563653536066096318346310480185112881308720432925658607305820877693784983045915954829172492599661898911511256102396349768934745894805339988164520696721711102531409524377295896649670862793461014060847784563912206786104872943006712959428200513086438503979632022872040257647729102728745213875216244454952382513143,
  965079881470949944622356878735252846875106053784930304461755538751549839690281431249277764439214318369671468639795721141855529724893048647921437932161367552600837783737137670320962692255918137766833150861890881583752904903726826197194363114636916356330873685112018279963060053432237754729298363611451847352477805993230586329538990832023988833425565163052479880290731676317560224455276218784695829111026488509239812,
  1202287250742030485686380885420999296079409674612383792671713000045647797063344500767048466640350703481417523268880177333710256653624257222854012019526872682277079270397134102937341672061114991093283453159905682067415902421683374949238574223079196617403507590899925705339745019298120077114380565308839813997689145699324991904972814813462230701576377177387702729356443249993603512936582383982656855953751059849028752,
  680687944217185635809695642072847821189233284172306770606658858727550520465211292580721098168858419873232346236042191753199962764542805680468817106147272923571193878501742988268389570273004117635603195966414630998351285114480110192798380993747944775100047396102368800556950019849788254399938052378893115804358786702060183892256277554160125853740304875223018833937987241001109241474586356499732221179463474638980988,
  1175073778385171350751325686344437663493049858448480688967903433671976638396753187548123259757151515895285915607005585592386088199864276423417205302188019285963569639786803103540606267942050238650221622880225444647399201331639065294824164174094767900883432337150159855575039390559410856927201630232117644824718980094974128782023175557732727309559045168824355161419817945364418783603074221589827506030436881339268587,
  1121977456383109368847875709635386134549385931774070120428259669012216115968282621857539947354914584479106106790423430031028502621418051159169228363304708867500080986241377587764655698071940040556062833541195003209308675454162637303000019848319333538386107875689488102988894298349615602448632686002454197365670336318608235079892020640414233173301536021775722489261125436643001575173753707194870109233604905539544064,
  628098174143715631413978292529577243401025924272546499090598175434526946453750566828410560973290442296721100390397838563349163383387128474847315419421301838835912809678437869479286541560286277889201883864000714039614614088583812071813682212396685180676809805732004116064277896164937930821975826397881497113775056063355042802000392845591552951424845241412807682633701086189986952555269236863936904973215841230346391,
  1081992035700590457663017209667100806655921332068280954049813017024740127063112526982336240775089643223381142838869535756458759539720579822061199756164741822659492651652333014081105666571465564248507350038931671623503225058873893116215744992901994868751509829703348339617142773045001178676099529493907308452940476956238038123881817118800153799887592660692810847108292197162278241290515728118659779645759872489574411,
  1162616465895531795363084602731159731104099905095850274561183841274767054840697301498192084456878029239084590402495056343211557177508674465889097791537257794019674304035883239697476055725966317235809562821437398032844868800261761633096999267042916019062875948567732682869141177436199558099219483473272350142777419319894618969924494983357735457514360330679510742431941948461486825785905100277864789679570279491953919,
  695619557367678840256616528164615593857377573094499170409672811149739261188790431412886153565337989609604469784898669426685553146437181511864318837388752003639250681649481192831189759833476704927561792808121410709141441700529243170150929977826682493875744109332058312979526892841814654733943919315590722851814792624491100577434281467361203028710609833964096772460583514523640490204956406704773507149044369278812557,
  675804079757892675711458026841915280914598467036842655635174460754656613230480991812878350571474088534824986480396068711407186129062013665092482273812263409161818784097295829423229545942327634935248311703475541649752941801952430939663448179436367862716158500551837451293251062782820595830821157740665449995139169456005270055033877441710715397605064848682519367044221425512739246403376428923461609569410672808286778,
  1202273617700711270549156360288559396187833888572551755096589604246519068697283896828310863450434787252591793847491564916367773434683848209002037260906721007417271877037871199839187388357532638316393317176303325201605223502698437138299791654924373933813127612565881621392646475476612147607954243782465040185125364767997104038851190537237844312938391432953072447199683489839417906827211065198974311111076865214123288,
  1088274901254717299420169308975112989108254355037218716291666343518029808050511722990274472154549735117830163525708288033068037298409920114900862242714288123823051337136996474282666286003937897174356711990533994155310413138372678601804369856383145589260830416802789406822289841789686557869222734236678623618344849218642593317778639673295666076278995596735295672520510201176779214608928911855098817547877074624449070,
  730842648152120609637479109266138793574884660861877479696512632543731919479998579437796400984685892420316827472289806143956740117909232621542287722225088287530174794236705543231569288993895151351099680401857267088359745506678633158018388951270705525548969434518821434865085113548190827578193391267132478751725583330674322250417141383961491441366576755128852421446292702250539220662813100088918515379133941531025762,
  765859191734839089387037590274648393765277325547136845190936840937802837105096147042198167614421444225326201724664108272391342166969576016132488055424747067218029472928693822016516373993340970472489207956954404862125175509618599728078638276008012594096054332537669564116751869767805798029709052828398465558751689648055917386296888694019981506268066571804393398116621777849355779862272306909271117024376848183652407,
  944637691318411811026805206556989701805759506278736016906458173106189999102083660354302639090619867873260812916931089850728029065615331841416029091011295331383211506987305330162828056615598390314952011605044692587236092845729215401544378434595899395909079532118103006736143199215733580418105992573838828020194177272710391070864073652214216841394787677299480757768709776689850015925249237963627246026139292689527028,
  650810446394242575860815853602587956432626683914941352169129129778740025437241713198308720036651541400001490963083009553079897084075783458589667641292132941425965329947649343299266327202065121696245728148432957134172293793724660187686540998428009300966470662572743983507568533398536978853973680231477344850007197692735291819604379291047912316957471243348467431874880063412677272548709440901472799235399429957206201,
  1124492132164317062898141250764805979163190366537417072916957109289630943280958253584909233859356616578661415924964513380163571068491795391980801037582553876123918464340271630344373356385175046952238513546326309525899021567478794386867057721870952234917304679815747409615680501418638233803747247015228090010476563941452072853600358049861029209274885725114382874885054716807410559175657211841609176898431298348941900,
  1216789778054598925773803585330445847897895087097030834648946789925628335218802633693548299088652681127246415094763710999214137706177297970452320786310793906290368408314809730646720961441737807400419673338333215384691125239137626794339077851964633775491555452938319433279402252323578769728843740518365574634122963157582284980770311578726991698037858479619125116055009106536724443475057667181397397668484253326227693,
  632772075628123596284575414293151283776563626745399260141560387799039601594658228367660486442521598392152393145343922983686095488538929032107938656288938084811385715951773745536771516090176704269332337783122970946112447939800869882293000069600720358628468819104409790807900332406775385559421427924778632072888434999995823136866123844019693681808450853146488471772948487112574139452664709697599595652771660330993174,
  747585379575090976378721028474626303238136498234889358838188886379182725815013031965733947375570388862793204643098322311045008252595951178563826963379818448076152876177307064460088906334336021682725021974400259687307815225375985357548570277862001625983816472696293496614045264746841985677933766580382518927418658519657441702620506927141799218991387212262201145452632121581197182678381209773864330291601265828899552,
  1159419155841390179661358105186571662117366514816422421335914017252907494582909108009594228162599245265065731738289914036422573886388495037231074453318371224546994857745220470256537953172681469918683033178821081314018600930314122875789583558245323707562201865803330042839314499994715510694182271509798416626666559968267727426305797145077024401991202414164628239628283025287012205862083760175355714994939651584147057,
  643084264324572141816938433513525378508489707056641998694704292049343928294492843384639420526751541771788785728850020968808697474440524167857646955432660070863397569702077760465276131625938638163971768022426901161327006794027249271461308964580228669581592062812589805248977955546733205985904866586099330669987849876661617511040635004757344295550325396199375658056707035229207826867994013988087625959113468145962028,
  639965495894841279872445661067505358675040759211415485270603458967974221945162189503994894041792794004539350340412496178225927933401340794411949840902871598375940031399173545950988807293544068420695808803485545848144395997281675613544455602404480611586541431959381712908076820252486527814755161284866545399539297555350609488815386649953291349401397553032282739530767617316527708050464627231586472506698701937259017,
  751505232730019757175200250051465533593630335944250207379836476044937072889712721467094651825786311279777935677134199343560423880690967180889025277255851384414222304140026842300191544205828140888183894960514650240295790326400236723960403464745162295768512852757420051748934540836191950237488215443467926273412608093567213358731286941539848376367195642102031554772630406205504710881900457810980169925907124890825195,
  846582160804329330760545391621693935314440988537840287333165117978375499902661079800903967847011581300438542674377095421817465356572934417157790543241917670188711765464208137148413441733530988533398780586040599918428846821178526217156925019550645074454131833755894384105436192629213146561853811623588393998018557167105358619290545883575985250038831034998539027263521737408301236836661808149255876735582569432162880,
  936441827357226506783711935219123862519612897920014443945009743752559164599158501218588440292407549080755614475906474507093942319915582592859528645666493261862751737364453566820925365828026158090111255279504979250129968750491162098912956231443937469951637292502450461750122018470831030935249844221660269597632601671325723631115724722253434873956294875742798663489747072080621600076515020049026375151148663563725616,
  714574730845498464870706133600288438135862446985310303431453799150936089334167460185703224181568982139761011377779976325569522008861743198732084963404136005466506790247772124717832195203890818407348683978837340891197227097285756634127737043312008846140980177543109948899037398099948654580278121532241679555068313782280415262484095350342021214006377045126446826513062435820583353657756874411301868709212328719517737,
  92658838262803006987772728986750853106192964228721583416610205192515370434463074216282275215873299694115228586402898596899049506182760155064963615182749425]

private def model_packet3 : ClippedChartReplay 64 630 39 4 where
  core := ⟨⟨(1754323661/1546900000:ℚ),(18498477861/7734500000:ℚ),(877/1250:ℚ),(1244427795853/5000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords_packet3[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(355561559871/5000000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8461156317/500000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(355561559871/5000000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9481490201183/10000000000000:ℚ),(560815580403/2500000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(97290500033/100000000000:ℚ),(156627889143/1250000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9481490201183/10000000000000:ℚ),(155314756459/1250000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4111133764019/5000000000000:ℚ),(1066647015917/2500000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7151179610353/10000000000000:ℚ),(25350077907/62500000000:ℚ),(376949631429/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4111133764019/5000000000000:ℚ),(1066647015917/2500000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1093625359723/1250000000000:ℚ),(200819835261/625000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3584398414273/5000000000000:ℚ),(133001469079/250000000000:ℚ),(33579025351/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3598603238481/5000000000000:ℚ),(661456139343/1250000000000:ℚ),(26476613247/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(798228381989/1000000000000:ℚ),(2120465407129/5000000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10686984368629/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1093625359723/1250000000000:ℚ),(200819835261/625000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4216421563293/5000000000000:ℚ),(25350077907/62500000000:ℚ),(226135009483/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2433575633509/2500000000000:ℚ),(155314756459/1250000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9481490201183/10000000000000:ℚ),(155314756459/1250000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8888767990121/10000000000000:ℚ),(151338194053/500000000000:ℚ),(142417218989/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3584398414273/5000000000000:ℚ),(133001469079/250000000000:ℚ),(142417218989/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7151179610353/10000000000000:ℚ),(25350077907/62500000000:ℚ),(376949631429/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8766181515587/10000000000000:ℚ),(797553128443/2500000000000:ℚ),(33579025351/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8507642970133/10000000000000:ℚ),(797553128443/2500000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3486213838791/5000000000000:ℚ),(661456139343/1250000000000:ℚ),(251255412627/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7230412759537/10000000000000:ℚ),(254263052459/500000000000:ℚ),(49914599059/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1734218320569/2000000000000:ℚ),(151338194053/500000000000:ℚ),(251255412627/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3701797271263/5000000000000:ℚ),(254263052459/500000000000:ℚ),(226135009483/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(497771118341/2000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1030990597181/1250000000000:ℚ),(2120465407129/5000000000000:ℚ),(26476613247/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8259661343597/10000000000000:ℚ),(25350077907/62500000000:ℚ),(49914599059/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1516059214141/2000000000000:ℚ),(25350077907/62500000000:ℚ),(269670516341/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7846862278419/10000000000000:ℚ),(151338194053/500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7047163655277/10000000000000:ℚ),(1147286220137/2500000000000:ℚ),(269670516341/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5759814274221/10000000000000:ℚ),(1147286220137/2500000000000:ℚ),(484228746517/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6302989402329/10000000000000:ℚ),(254263052459/500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(355561559871/5000000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7846862278419/10000000000000:ℚ),(1147286220137/2500000000000:ℚ),(34096853121/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7846862278419/10000000000000:ℚ),(151338194053/500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121931026293/10000000000000:ℚ),(254263052459/500000000000:ℚ),(376949631429/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]




























































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP501D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230402979873, 10230402979876), (10462475211877, 10462475211880), (10696203222509, 10696203222512),
  (10931573847225, 10931573847228), (11168574218894, 11168574218897), (11407191756856, 11407191756859), (11647414156524, 11647414156527),
  (11889229379511, 11889229379514), (12132625644241, 12132625644244), (12377591417017, 12377591417020), (12624115403513, 12624115403516),
  (12872186540672, 12872186540675), (13121793988980, 13121793988983), (13372927125094, 13372927125097), (13625575534808, 13625575534811),
  (13879729006331, 13879729006334), (14135377523865, 14135377523868), (14392511261460, 14392511261463), (14651120577143, 14651120577146),
  (14911196007286, 14911196007289), (15172728261220, 15172728261223), (15435708216070, 15435708216073), (15700126911803, 15700126911806),
  (15965975546478, 15965975546481), (16233245471686, 16233245471689), (16501928188175, 16501928188178), (16772015341640, 16772015341643),
  (17043498718684, 17043498718687), (17316370242932, 17316370242935), (17590621971290, 17590621971293), (17866246090350, 17866246090353),
  (18143234912925, 18143234912928), (18421580874713, 18421580874716), (18701276531083, 18701276531086), (18982314553977, 18982314553980),
  (19264687728922, 19264687728925), (19548388952152, 19548388952155), (19833411227821, 19833411227824), (20119747665324, 20119747665327),
  (20407391476704, 20407391476707), (20696335974145, 20696335974148), (20986574567559, 20986574567562), (21278100762242, 21278100762245),
  (21570908156615, 21570908156618), (21864990440036, 21864990440039), (22160341390686, 22160341390689), (22456954873518, 22456954873521),
  (22754824838276, 22754824838279), (23053945317576, 23053945317579), (23354310425043, 23354310425046), (23655914353512, 23655914353515),
  (23958751373278, 23958751373281), (24262815830404, 24262815830407), (24568102145081, 24568102145084), (24874604810031, 24874604810034),
  (25182318388964, 25182318388967), (25491237515076, 25491237515079), (25801356889594, 25801356889597), (26112671280363, 26112671280366),
  (26425175520468, 26425175520471), (26738864506908, 26738864506911), (27053733199290, 27053733199293), (27369776618576, 27369776618579),
  (27686989845856, 27686989845859)
]

private def supportGrid310SharedP501D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP501D160N64[i.val]!⟩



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

private def supportWords_packet4 : Array ℕ := #[669754651769771502099748896085078955475291735770069881745171091836325625910981673505482195157243876953501405297400531798399768951701090449059687338254675874224434216687120979684056831742380218241352654167391396423762292237316264756534045179506709032874747673245159431914481908670941132739227159501366760184226502592351806898589176397132812992629635445333169650603658738081115914397060928051883317510295527837731527,
  995229180531432588901456495254676487314165152992044546180569258536118741620099424446092667830577745662593504609509664386855384514276616542631581175801547888314052017110914564973983511191549339643624591783345045714416613805066623773922809589337058574640722783758324180382315035303945456648595929124559493379146562745954016976377057265918934300750544235887354160274268991087053518719938374283912008293954982802498816,
  672967039384849027335471931270818551618483364212015257480116767771037445821106250334616416612721125044404453902161051535428511428963722186696667407180554221962538342905564857590503103105749994228234221578461236416727436606421567604917598392116484585182776894004701634364840372636643431369129185141096804316179301419220724388851779903170658909680967633950911570016967204426221722418783642591410373132977511680815812,
  1201377833700888005502161284099212968368003871918749353369639487120637743265492070636219850259645308290840105617204110068857950060732732054985140455152080887113036877104774883446953102387619028261898761041017379665128185073620974971183412421178880959447196759660564944595765420481580138057066335088315436870780979588203594880729005795343243717387423993500918952895683863796453133102871670753093037561796464850530953,
  656279957718221886767355440579625416137918492009943581271786913062427517603504622851487635483607839471007085169478517281433122423257827940382411998887060972315678129763244140652497474626420417014083921249169573439386968765353561320878631233022211929047349148858420266846554813904077160177596295544377144774197130012225116324347164658822067367352916374901820923892004237344799304270472776017528425762253496316436962,
  1175986827786480919014587554971929955962478705879341548233240761763965076054760411321755343270744042720568217320991207008148530795660844466063382080354782450849047061451178503981148683650578065021278803063208078786583234823096403862384650997299693867571822262576379079282574282741918742717315692440577485931435445986844834419812198717842054674424464731541629305822707728855078130725395052612273407133741821217555620,
  618964051265192916547742862076098419251559916054110953433588758251861541989768119959180014865229499787514640145538804030048744036461896086852774765134375958728427599874537888662863307010038848878550888379068892707483250426658671200013180482014380383526005621671478843262070712037916157619625519877565051065597646295898628033381328445360088096439490660721443121746279129517647608503284770645113360002118344390900480,
  613581461356364455391563368624287898581032525807255234950068193140709568368461459762461338356952247751883562423006881606467377413918613957118405384884018297573415589168502762805192418711730837303824829004876906648582015836270939265415546655835780020738986727955039518397097829945559093434028354489618475193395855367047604248263677297428454872104496652036820142561922447084015405168662298763588463085463222514083716,
  1131324335895825689886380520729679251457698445264085007082249270804311224258847198340913002527280877478136551065155297655833941221565507565585925763670138427603631038326725102305331492909200844138537019194434093364284453229850950931367185705399074704909870881818272278400057080602940189526566524084863967476134561318341074288764426493749821691826523879230715682362591304663103043440004345100504899142610465672500403,
  614357694398262534367595133838183036562830621728368606460014688735929073139213049675627649817802502860676012916845454154165346446782806216403800347001460386180724161481877981943672876578501416889006038849934685550468066999685955709558325265976108975128714066070015074586871950222986765092813980410903182348328459324213800803158545970034073223295970624679835949577594844625515981214999173475622043863818152228196422,
  668461679523476343311268967617084096255393712999601456315708648262732105557492714309008841534976333412564791845031167352692073412651204220932259034588508256661163633667775323123711589313347999580154928900759055702370378935882418276951128506931999632207407943466220890498759746786469065037450501631369065137066009386157404546236134743855427521263953864894143015835434766327308417126264280544409657358203388252771888,
  1109525905178537394940850859694498558184555130018219793804815850430137743162676781465538076544845802199894081066695461391196514047888359073020544339245761340490290607083668123632937438739233220345102476248777362414870779799184340463050417314310948056608608454470341085621745028890545264721850539011906820972671796728195978574216497345507618643265065486369271863288335650941628668393187908224133617149733338504538411,
  1026457008578721538418070649833446259720471171703388461939254321606576718574415387321775462377798453580467976464055499836082562522021149658420983530470110827607835060670943122854810676719658955250519322967236405003827455421053186847440588825938356252801650339279120263924251577141778772968318026735088746580730877184549752736064528748135548424828901886269218944601372279448361649070027414429712898994171622461891400,
  687153193290028492075728198562594912157436466807041008843569203760787579296656134301913865092205519514904709768789871725016099943069081707537850315609446016140227210434412126923530748925780900475716348655104516570496937596466798258178223018342394715991146813136943764789326945901754797816024600170713468912254194567093404415482763430885922992858733009919824733546337687309470460776886371605336033191166284676078352,
  713726528765895525725075294267995347352448774063557206010422830512254030540897294314554600768501751549851865688623394812374280423150236765463030625108378323021433067385155916616987813970098233117591079128865372967272747535731929285805836668811428439885466325049515668959444240188457627100984555477699849119736148752613625409107413283975729370151689383670539681384168766898502109864125445761647048746982890489438449,
  1186019093539375368519828309208281177824428754262906635787722880914850686657334826391431466935733365179366530716162939063620871488704417217494563059121783914853362048893419430375175959786431259987431786775407254999122689187131588333044486126063420280824337073267523863706841599510648224702467719459455830252343694778721007129680924496179453897748178780650327812003104962996287894591217981686003347610127586231954352,
  649231770500250286202791121118796616206394159375369013597008651149084828179504031242452205984130267122153019249625679044698427991625027924885697067913391630737254569920406641238158817083769841286440792148166537796748036197150926876540031611747782058736694746931770720949527247359526878236381191689944817182623182865535308829503015022553573614384588930160902982425900932246008919481278988694790765452758880727316203,
  616624274891885020987348848226221965181954596447397211434476730227453828902473899481888657179738035157645291618269217938590242993209796704354595024109538625196910999842111009130435585621387877542372772791353313311671506901482472304829764925257270568753225684114198304321269559998743825001237480780701788133620996011481282916155117122495945510219776244198563515529824837641789121220458689150172652162357738596098379,
  623399286426795762546498765993627796864509601496631102941673106666889855641196357691549168279731275866984261255659984200652917930768881889609007283006815875283746782151727161503376018055164028165650837019152674091116517275407613823686981043781676898333714545947155783967698691490315783145092840603488226212312141124371532285331231538449901739952104319997974602065468785726886728407430988568549510417041102849864007,
  614413424884504657795156377738580089652952660418331430535287972117746371814453704090420480228890559026397990893451083198179410627632008291282716563965517931799091796809811049501329338596997816383628171980413816116098036628240466599676483053737655037920671431048975134203404226896225522937440293205896894052376673186166524211676842757392761840559794614677295279368333664165162079581401357827328166757054923007548463,
  1070232125670048556238997440412779245126805021925295101049778091289719709898753976736741654785871240129425947086608778502017403448004969820591876196226608670340838848061129010010069772314352627937390128804772502627629859499103553637419945972981902162034420864300299852591021518205698895963343004558114471338330169841386291615080799595411015592089150851741046809565656866912245149109504615099202189620747506817213930,
  1228402747569600450908891348949070303782093659566815144280288470544777260255620641082984714401380329890292445690068553205860048543564813831598191598340888460600196346489619339308537957590820359102918789382960875322007573094558350250513843601731641403172919232237787683740309003549179995963691275765148807278925427197595256554274150579185391399608998277148798902413543070784980483201587792557333684615704370041314838,
  637817459473618704621557157692726501887813898252290325317051374224873459278594106340492883636482915937472788228107385530211179537878788287582611098141726405851228539153399075224221618695542354591520517055115123253050174006708142936010342815538982683153808244888762728703102819932210768732683699546498026600318532954799757577653212693419144334975760410549197843191249380161658415477234893795019222846628301942135915,
  737474061407088225902449057612577607888644755513750088695053263799794658607975327953102038138105360767633799333906960130467012043712195190314119463105951819400268381303985875999535523177410816236711291950824594554503813586218931729424501124057433696588680223862930944618471465669452645480897634707331674399744778966572717527703381858425275474027006691095356473881609333721312276296093924642953327005485236451629865,
  1177110280626059101559716853650171766084135140159183493222746145034032926072684547262275149243945751778859627148004396222700966609004669833968060840465635344938439341599724717911774951941155345816886488666373461276535500628925971774260982367808486097282006057844009590499327890197002428667480089871629509593215522401441673188499689942851725781126026878169138045142560112893474038620921669619416565680121508417906524,
  661512583522862847041291170743973277764178591684884334257080346622356065011375673903078558829279577853218750075230500619531016603551968046389717432351805533880327653310588242856399886094185126713260089860368009858370958471737316159465005291828457368826217998526769350845928415380953328425800208849031424037058621179884537116756184579592364305784280205182773615739933341680764775210139904343837979728757262211145843,
  1097994327682615562057474208101559146525485953337943189094934160634048604134096716556526629647868865409299868320778106580958084085065038542286376447173656546805933825302564232263127971976765211722722790497961865027949878378970633841541696419342401438380037635230638836086573775533853181013360036616971404510119210940837077673605327877606017138783152110694659377607878681988192979888662499826662716615031966349595681,
  649738538529679762878114978432352504099910624416348612353389304540851416753243709558968084685291225942490677923431540865309628923992654901603877143733979166599126558819018639089158901380802852647484255281576873071381166531912938034203917702507221889929205580665835416090401550625762127047017751497774008674758637175244182593574663782446389362349850599726433696772947992377921768913617500171643405769486398784280010,
  796725859612946804971189229250182087760053487173190319575327138674464542304443828563224952906805676695452996523191065841764252580853703906545210787128777489350323633715525486514044027226357040918614084435962208055521909941416044674549362877961216138875644908851986139744794494135960506374724571893692469529060018629395847467513584489107986227453278607507645792948521119683384200550847592712872394587353775579030633,
  1178479226821941944782418490773388063710537132321515198965602784088777596834861456183573253664622443522263979069938320660035690187859438062652993769906324402067077217705493982393222054075610609794728156898268096373670720838018970058387138118505199640208876266044217483503310712220291046973009689770585217565460508598386992047009237051238344485067556073916202023226490864756893451681942156862260232545723355432753523,
  638819623450777762482184503944900204447112627333183045010739217389310875297638105458299671452882175703858456152591176643019576115893775645295268968579751393518234574336723493095557633890830628014345772597229474983536475019900528970745586091361883469474081949324597156710318473358508994673660856850399773065055781269780996408294093656014956532584245124516806552985974081612013745439525977973361826965182958841079675,
  768699332609232520497225669935580051676375280206387758562890177481810869198984559735096765817823235669625692372242187980995213706463519791911695898370855237519551861788220616574357547105822088596222201704494391932380456604270699917193854234329601883072141289778594376257623444080340629430889271412301932526340574586068448995616861503210747679147058042478801249217270636987679068232501178267438135482895354597257920,
  1114444844450984079345779987456895722543691665358743614062926262680059095178836328377375206397687540088526716456478400434045740326121396072620527702442730161609677268148327530529599983101050902734250624816481583857278827396656927251178950768537636018464281740295934552145454992923093317192780165276585051830376470845638900916220487642185245885065589206916529124633972384547152731913347459745743874327099352221396860,
  1164428143277113462334099710242821654415255745849549935657190934750777821027790926482566458273505314114310640337008170329149369337240976234045337332060955249754247426700749880357984079403966384706534006905778431077632966052670945454716107917465018838182442487671828526382400634888307133619245106965908080699772777572399707514126592395342055114311178857894828664316958563883409381640036000958732846393787851477788782,
  7149431551845961895280431717145110569213167550424388967342626411172172962967414767035024541401413520313002925575014151478908675715509129796311495722208093282581456727414685978469320]

private def model_packet4 : ClippedChartReplay 64 551 36 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP501D160N64 (by decide) (501/341:ℚ) supportWords_packet4[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(557957149243/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(154454106343/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121899295891/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]











































































































































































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

private def supportWords_packet5 : Array ℕ := #[1053318320660315136769467969805646406942825394041056841916995882360460359367264304445075691407683492260058235178469690457919602191077650455127009431572663174751120421187092524277825594866537818100355665959540684777084805597937195464548037133184439316412526128129342653987309772273756673395145567528083713923336769206742093701863011278288646687193463078436800584758142483108621829221998164376583007440732287891108023,
  659446309564898055918189123271743521271957486489186713597692568368793372857006270483751583381106775065143777368776259906553309991899188852817886708850229494610955875685107954786979877821946974575440715706901708673304532428141451127114423882370669717203116993746762347292786974605067969978887890449240412013876009075725568828770167118213602648482351365198876625044753235309549709379804258252897770508273804696789990,
  1155027989674455630843167131373019636825840902197581524319199970341314278873291714212229413907435609922713356745837730231475326747543293908002562226464935648578633572679903242917278307639474299740199871168964740644684577860152045351996164174311885051414836107156007122713087144786054469861175114808150520135185923323083223044191710488210553856630591891977565203620092368148356386557860041275126471760791557167437021,
  1208173180992152818216060457176278108903888850595530626527798780996634767189371619229372965112494395182288593186247441488523202263205660862911375484879992421103391671301761037029274597244962273218300714326879713154286225010555095261166982214060853900063263726078640552899811166799466389087052671158870028577341656812373947913488995265242767155287872997066253517263076348103376578018106557194793951995463855418625770,
  1208645279518767782601135091594345289487774441828534881403513068502461181025392251852787283200201142727783351484584223575910349262332914507330260771733463777221162959471543901721290454946764297006996639407869127852185142462178790744420351107945571702610440933460252376215881300066349991281957761350935501342060414156373678790155305146082626540377882159628041132365960383388889835532962389429236950686387809270611114,
  689177371260687603331065043659092068282221644013542165494385134015092674936273468569586528863847233008691032510252456371451998630618132280741810459589783707814163132639438594522013710542564358693756885796815195278626417678002285114611947517073296601077694512529151379761654619696043477471153408185113153678084250602667644194415384387992879296536981462233475334622035713407734863557705136175146178816191737945886772,
  613724807716975439380752948347125562294350138970091076840318907407113834922468849334628846675820105686169054885297729381237358410237906651326889551099227466179857532781416103250184729016357428398577737134903077735920936059186073809225957764847676880701611741721915131960360415744200584576870662380893203323003090667768449897723316004446703867311919597628592499988435827516780300103990144573166801046493015428970727,
  623249605528346309411805054540866820658459127172132562101923789617154698795638573805242966069204353430021110398593961335600623670799320916412653605946331844105044678093405073427496470585630967836902168079880840193598795493322882732851752288810631982810211812468814029054354889884665554939164111745404714614146007797512437270913471871293916507533498931095245819203231207960294067907934422651727655514500316371714567,
  730250635236631743626435687113656858462944449857840601841223180417055131027010310363506748955231415431180497162952740887384231370352211093408558504858270523861209427940715703137034797732830052652041232314966769934289535327737932414071245662603188124619767373771102853810795871440724815034260797334393005210856023953177510829402304141378359843602890882281450622986067972039726840812861726937915197686209800832842913,
  1213884222473684404597069985954050148113278513721835939081469252206372206077842055956723353186749579283107912497327825583131872066020272267878800387594998785122136748162468567921224532511980003723933679448898727482182323371135972140605634779844026236622655896707559974083604908769152584890072090911440256651257936562954867022688101853895094960707092102045163733877534904487024096991044793701083646963259380540432511,
  613768311549785460780711274476380881359016463367967114562039284184023300148539269526023366721909478811036028397940018624903316683252705951882192552223437791003344580288105796930992250853866471181778021978605813009128447734565476861901827653150086071645663698897326629731371817628041854221521597639797552293269026553770604799783695933822967837944909462504826027996384245589288138905431429501814201897640671251542355,
  1205251970954623964058529632140402506361136303997001018606107430083617326617458169498063722257578877351407236059461094373378742335339331192055936592396329948587806904411056905371765964081988001107959303075013370949470247768901105610227325471216021854802316538391652840570700114166240543439054077184168273671765907011682560098285431091391586514881048250006531157002300928161504184201711663716460060730714363264585087,
  984596201016962475462472026000233867908513821860906406196180043292444008968207648694212475935541016360933193565203372546757245764140352526532259787693180294150753710404030302203045488429720893552439853125373583890350960503550118986156826947515359564617797753096662738126747410907706348468391649035936972441620087531784769887848590507381894854254923438248498650984093551929250579496084316181698070847277152187863391,
  1152930886218875013511477442034270026169043949368022129923600882160401362926840306301635870314079565506430357499145974912496454933244017170582002946028621173365642531095014566268784162536071904002895868942080308537041528360025700736492397912896780756500207461677117845847702896777400854802180523659164452862575820183309492807112050838345219553353849780130556529626325211832800234023501418862598339826942466474102837,
  616778151149344982929772588621313795132349573203249808148783518583075201157171728337429196244953359350222028052174460015975772049495982071331000868848507219748503140505238780175812012599578650960422224845726335888311956176469749196683566543217273218392585987620121049043887632958923577423473915883203369970901097372545867923298211229482498612389469947991113592640788292373484732204688421416500132005319616099830767,
  647386867130744099843492482506286289825977972753587896759757060274866947510046746427709194122542773594264560939875004113618302800912093097329905954606492288595199683453243812869783017733232229880909321307901373860180935403738139276416744666033149983635674154878515948173649562197623990446414574375732706847639016899780089381053354480073617775858739019107904283410895818391395812917008039206967223485465213062866267,
  1179851791754910769264658694309351597059306904733645177746592129025877127167644960912796354412409820002543295349414800260157840338804386603038470844125085177426358457142859569762375206669420664812265691923377284381237355221475894754038185831688288992416850778052552007452364475504486975905752275992662495754444761186742323810555904881934902615599800870500440874646677143514205825379686493030586093990121849913705683,
  1191202103923348351278177656360325663359842798375547374958662746526560590738556842361823462629820167330964223087080263667131179853190008901442326525517686376504660983023402710286172120726330389620735932706121269504815988543077409313903538022592814206693891493489368446428363705840329422584156376297854858782054199827534547834912182132780802536739841404238178170074159389586965867573341349649408327696000068852268309,
  689187324501428611480257047499705752381196514418648735873122425310819361674735999800728411351902266320778855668494082112959940187452108434520749249587617631328267122072981982059455088190393279598053684596788693003540025040807400859237367163078133342275062805208241297819581841320944351867715558906983838847411263588248094278953959688662814120060517221544598215662098628164606479747900137950020471866077997528052629,
  658765298678302948259121722534125574970355010926352465275270387971762165058547888497623149897394412063208412159628250878551335208247084595447228372996150194554530132226025611922082016420394276044033972461477535759865204399614389690653862921699148734005120677114937922956602336243463358535368027294108463789371127911202920793228202969796622733583443311300425486199355277568359915005860250742665611083834810179637560,
  1003049269178857120436500250276303375311966392870539156417367045874797007132182148651771129412127839722721372196824841387248955989896797763241812126292292497947574472546497707339741621922667910835830144804477197172856355697615131379113976465060648391636185304918777727353826453375175756408445068423647747932081022768273706119294071666605662421751903723295534204743564606106813593108489523989477029003687515593594092,
  1165467999047938406510828756725774103626910840655370499530750948367850732270156479057975063496777125134873926050252700086957268083344211818919238465848689854515568937835693006487931799665196055746930892508961667750504048140020903786922983307306401677893929325155207014744913410609683740265004836583335377953886515679908523499028635747505025495412144529891994764456033649280372379893315570165143027848646068347469187,
  1158192959629770221551288787098959061970613513513761570434543270312410485859779507431883154567579360151540943438971786829166955763782318202256309477607956474010411928797094934591998659757800845611780543694025409264441701784128204779659779602399549999207484162487962175643057817242623570373101329693331918252664560559999401224483654397078530623257140074926355162806960718078444425216858733883515575399163209463236183,
  1225954060298205446777146505779312672692505126476425308293179072407916041987752221863570792256855814774500101694390782495756374344574707680367456539342038874840517105952237672572441160316315164945670114093917101990082261366816590293581242046397306494167704108559620777963352546054290572876142274730491086424714785794365018656409244072962299053806518457155234400549523782697871170615659912857139160043877476616701233,
  1184817343451088746718796426834059847974156672862877583365485998493567347902235381389759834103869762218749583398491958994153353055285707459038264779023731078650197092489914510059846822360233786682590456915224885856821770915763249176412583079039407301132163947799939254284652829580393954557717020521395314966837212765089420356531819426695665797193950084252681178732538545899655919308793281361851886978814317597431547,
  1178487373446354573069252345053762898353844718391252217748485565850991210934857774408427623882137384396056861421458021946466467537172892028808094852055045946897754513447938531341357612018693340763156794424784867627007149498239427522174035786066786579710458029389264345286343461283757511106181594809543731366080078386661658517100008311621364106040118368858101554355275745600618806594668095959276583256861561429337332,
  814366212546330503357189617199298901416159665896969366729519395909179599954786979793254887336068820972104764078683624463435726730889271469616559985381552308097099164779834160685885590907054975159983370099060034484311193677863353725953292489767421783530078898461009946965953492865583949711765920683607404994905944326784185383731378751353433780623181764755939383317156320141748749978562715864952667839768657553906472,
  642146124370530341752776846376851859730893227300639644139840031497433606219146292287577887195803465128247645130377650623408155078494906999044612293398110996939490875802746137452921892580285505670140664172435155445320415749694783015288476860876328996938860869967861683174798258202216743247244134373144805546857570424915580029601786009386541703081174374021161253068834335742640061716240380838229116475141200117340900,
  1225728062127716512985655629835747445471494868472383412330847662697257355280064575670014353905879998294485022251390097954692344164864621845815275170267359980048262746438506638454793606420778393561909714672172273798793611975165852830026810001678411652135824070890278741423178022263002518397355272283691777620345359726157130402136086858234478333480309987286983501921269099994779346939862233411161559548705257410773522,
  1187800973901449626810527413422451301699527707896418324374406026579382271304480793717074052592123757267822205676587553698494894834013391050442303101952540518201252758498462609475784033006087524501663385331259699118988609525129074115864680600214485774151328308695601532201858842487164897884503484470152176723841581019277105820184487406604397397232364710476281558115371286113394026856391685397017587685228987813958652,
  671984726722227814074631855895370045032460909009855937702257627886130069346109193335206528210328716767196720380456619528713579369069386045590737394488993550435369912344961938980851742342001445542342424188065803956002935792990416131186538786132792354507295997552164680290698845581039368379229175424725537462879898492591092666460573907073137671854479368333031201148126884627428816634625880358359954467809918777039553,
  763188129012933077449997768945933146246021536261625797534582538596368365423712664220386237219323994991237514096661264184672202381896815841175798448119775066105887741293492497810221823394015860633321055780767881257724402806125241194078317038051947589151736399602074382629678095538161427618703307573666611562244045666225535585607501210424680685699133688879639256132094694405258363518965799970827810493336679571010896,
  1185736695642116895758761783740943321388970199432199562549722230696235659978439486821273150561383106107115748517702995829130356919991569081876290460374303006195149100638780685876883758343020109620680168586564976416435562237778801395066630156277331595650200870464944287673927708917095740940646905649573373975871449920847485540840606787181609854960481560103035631370429378820128101809942813064405731630870351000923868,
  1080225428839931906572317756434240104113926895675508756158589610120479315119220637632695901910362842156984646681336953852113106786007006144807582697506678708545441610273509489575287183108439231820514123191336204265053848533357265590114806225024300380595991773616524574345042826852075592904259932317190720727364719243600033691398670857587211670148880659199945867520589192466185869142820723310552105025324327555257356,
  307663306152258127767942201919233256102817434869396252696072240677081539168076242628336049927527333419830779583202606730403267888308020392926950028796147206191495632460171019975839592328805180375566539776128868029967014007275776099561206093155417667688393954944379539547866825281994988]

private def model_packet5 : ClippedChartReplay 64 555 33 4 where
  core := ⟨⟨(589305113/517700000:ℚ),(6161053713/2588500000:ℚ),(877/1250:ℚ),(2477779994169/10000000000000:ℚ),(862511342611/5000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP251D80N64 (by decide) (251/171:ℚ) supportWords_packet5[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1035395921/62500000000:ℚ),(20527471597/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(351171383691/5000000000000:ℚ),(163733346871/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2371575870659/2500000000000:ℚ),(111022470841/500000000000:ℚ),(20527471597/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973166028999/1000000000000:ℚ),(309755546851/2500000000000:ℚ),(163733346871/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1644912554643/2000000000000:ℚ),(2126608610477/5000000000000:ℚ),(163733346871/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7154473475477/10000000000000:ℚ),(2022261192889/5000000000000:ℚ),(375475852267/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1644912554643/2000000000000:ℚ),(2126608610477/5000000000000:ℚ),(38495981951/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4376504080127/5000000000000:ℚ),(799081611719/2500000000000:ℚ),(38495981951/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7195612018473/10000000000000:ℚ),(330135498481/625000000000:ℚ),(12947892631/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(124792003751/156250000000:ℚ),(528502103447/1250000000000:ℚ),(288970711791/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5339319038717/5000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433257608391/10000000000000:ℚ),(2022261192889/5000000000000:ℚ),(111559638077/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7167671999137/10000000000000:ℚ),(663763499379/1250000000000:ℚ),(2055049381/156250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2128440953531/2500000000000:ℚ),(99183302483/312500000000:ℚ),(288970711791/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3486510451879/5000000000000:ℚ),(330135498481/625000000000:ℚ),(248486899977/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7154473475477/10000000000000:ℚ),(2022261192889/5000000000000:ℚ),(375475852267/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4376504080127/5000000000000:ℚ),(799081611719/2500000000000:ℚ),(163733346871/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8891305171261/10000000000000:ℚ),(15059652161/50000000000:ℚ),(281367690073/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8769853735819/10000000000000:ℚ),(99183302483/312500000000:ℚ),(2055049381/156250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7167671999137/10000000000000:ℚ),(663763499379/1250000000000:ℚ),(281367690073/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7400665654813/10000000000000:ℚ),(1269278584839/2500000000000:ℚ),(111559638077/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8249763166593/10000000000000:ℚ),(528502103447/1250000000000:ℚ),(12947892631/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(433784953069/500000000000:ℚ),(15059652161/50000000000:ℚ),(248486899977/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7229337949183/10000000000000:ℚ),(1269278584839/2500000000000:ℚ),(49305872723/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8261929902761/10000000000000:ℚ),(2022261192889/5000000000000:ℚ),(49305872723/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(309722499271/1250000000000:ℚ),(862511342611/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(981595478719/1250000000000:ℚ),(15059652161/50000000000:ℚ),(659954515791/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1260775179877/2000000000000:ℚ),(1269278584839/2500000000000:ℚ),(659954515791/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1409565078133/2000000000000:ℚ),(1145287002959/2500000000000:ℚ),(535962933911/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5757892766927/10000000000000:ℚ),(1145287002959/2500000000000:ℚ),(965940475157/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7584451016723/10000000000000:ℚ),(2022261192889/5000000000000:ℚ),(535962933911/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(351171383691/5000000000000:ℚ),(163733346871/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(981595478719/1250000000000:ℚ),(1145287002959/2500000000000:ℚ),(133825060441/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(4062427103047/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(4062427103047/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(4062427103047/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(4062427103047/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(4062427103047/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(4062427103047/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩],![⟨(4062427103047/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩],![⟨(4062427103047/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩],![⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(285325005789/2500000000000:ℚ),(285325005789/2500000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(4062427103047/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4062427103047/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]











































































































































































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

private def supportWords_packet6 : Array ℕ := #[1196028075242262867078358527358563677432385559390347598265468250691648543629981978164827576503038104235573463859743747655557911280972608742646953895748876999054058454788516970640471658220918544214195009769473942748927100199111668668567280895239763953910311169185061656905198963375779847806449800666680330960279691551036422386324010362214956933962048230535936938527250438793545773647686390828405184248228008137845325,
  1139244144928235738287390191777340859538717692696795682262034856129601307435218202530768519648975848596337333950538831294918317154753146833627556953857661731127819168260213425239390172876940074893861351072631132869830077639493422695913028081878660460685151230801522460199522595256034890977918912033533022693635129537425293210719677040484681068318219410754266769436905121069897359612962764235094444619052380096521628,
  670911141103755226084185171893570909935524420101457625848493859634809802805189345407300306647598005384469723314592896245016831181055531010279548961811597474128530795099256745615621605996756985692846602743462696040515577197910404695363241552109602513449910374538487369536591517967534412020636373814896901193230848723709421006443772870040406953838445350119287728446788076792477190587600633234097684295001787290620735,
  679225323621575474055517456820526003449074965129655762335702619287553094261750324797079504095256980228751825261124229588417547205260608028817307561645774970140224425889606996097594150003641506900666084131686922147679352506596251783431532675804615841480270894322324264381417519112726637511059628854314170886423459174001434085969937321357559608014036651243326331454686923390492777783819064862546446077348974886112270,
  682120969225228173931425631654359483136079820078683204365571403115649495210617202794982411687962749882798958346828607534212731193026123857371394279637515084207681768649836953657997954500085591750712997686137994518568214159654159122399051488568719064842986171205253662017520036035695600868495990818351039330395869108340285591640384787488738152129556491922117829207068511829895123587060836417563804547346690059762168,
  1211839653158029925936691961978692656840317828479510928324706407802646950722283847090879611757063571049262584627407037501998548512711561061731057607012364777794138960322341722703676573453114629633118656709650562759443636311670142588705322291310236004755447531046284460244536343338389454512805240784688376470296531983779639710203880204873973215305159585720937548837863360490944534466185064393643947431373948369950093,
  1023297844974827511817658411988607696774012105285914755127229036490371701596355115933446591528687853562257035525745766737057080550188520376685932605311582904909601522890714716426622440190693502885809408352532189157896976449276262208025411795496856415422758506979107210702063552028628697771090544738349938916933491073521002861825985790594579827872599730218558950357385368612347294699018039054069580980026056481106816,
  1084888885322528954133330947094614486112164150885819398300855060249936450636660717306113487515985108604555674785688704106817601568780360624562198917898048461152615573267548960912370611583273931323898363628268244810339371035987585169391040515345119882466088812910813261784699431655198274738513277154629664710193834745494504538715242586396019191329190685905451681491709261880540714251247177881992240574611295833857799,
  1134887299663348154014319280114570669855257910248084195200429628513898934329820530790212176778940077586872808119473413765202662519347775030063508258085962621084030716012380957121758532915662004216427133472087424762810586242591213729385435200994547085843777701458965054090920158682358682219777737845719588129982499355352662621954471292338608365234228493125955909622953944409830603395800019421017736752788787124339813,
  1164735116307916071482148762767059647621520041182380898624587913408451456432131286466943200157675498042156366643566968321658194168488787287300330989482768139998846538563563787126648943901335938055472650788224505627192140341259611817497252395319762981129085590804536211669542244538608412956446647746766750869826970823665837446998992336693904996995869457604880175185152428219038141489028421423724968802763393976175945,
  1114799486571717361331723926491826935359675317815924274365129228663374782411655310678459215827380010938812822101986108930060435547139065257133835319416218816267801443434906387122754125111684539844910132608225801772137385441157521502557150273117463019330228012131801043394198964969209549604920374152284866409306163680747756333099468021977453771210490446067916218278560350793936807102041245844744167293563090482168237,
  614572363646457835361136035592864251438375047765783693433839140433315372785709256977241095353194339207623502298152078791271676146439967231096086873418726047346526590436425515755206767672376021161483317392311294425673407179694000907816060830374619929966249020841910721821761395121992177916767095072433259710208721665210180762071353964513584081804285313727925333974272605006410486749220995065424779642402432778719989,
  668420583822338570428576513015728634582064948291284194658549842899977036853138078762340689769634184466454748209202934236261895726710168717143928794513693579367584358095373042256135795709171717366372439746865350766246066578230451951072460294868140660610520928376180434760275851260813232206418038410959283993265481048904384066016748062801896905936954121833521071441921231451500433579000002200330301205885660244200427,
  680911453985298847674739623276749303778141221080706881522296715224846242209571160441057461461216240287069781998464512897565234152431665333707480055920203745730364243705481858162915809431506733577638892782678672925721557883834942926451406307811371687112900297566087954677363754862649286686250344692241610543710199598792731358215520274660619370144492618335407217504340155142082698487799950247519034714084987435568145,
  676915565992019676733233047756851941655047843665812988030413202215995830852786012308705567860338021347156463678646405444959981519887791982915891110162036921729180974735877328804599090337262796156676764428211898446664988138394673481063560194232160629600742996257289504888440179289058848893141174374343229005879101978630554297328313547049479905710049535909565932377442307603644544441591396110541297167998050380363746,
  1193661315658854191623812597349665296995705117541709526775178568436917383992765279470124508892148112748563466151300285095891417366618840996409639039191863897352651485898967424202853507167073287143927120223981071215457248150377177265813711793432417004068249835860566036708510896212421111735552087708380634625420772097906100287867000371245718239452719602674245915919699069072077889287352652831072436728604157531731950,
  687391104541622833910534075880476772641932966884325303329351334890427324307950725131509460072187592985483033114348930613814790375090668364352717549261914011563473588321148554540506311792024801883284649738927781378753207788146411612477306009571632160196827850282370949306140555491919399119512500400777091881229866028161110360771403402305110264698255826960713544783556707425381343423639831130036599979617960754430118,
  1041896084175928904033711629559458848933401556342747528900626059336680492264480642662774578379107833536597462002285972099840869040016439467332599369913770332464504572505086181804223101911676855521756871664510918320294928714891016973005089186260048376535466497119118526010995543484624058130686410825173001548948702297375727856700319553628290304463380645817487612969403860094733178659772095041821437686263357843494926,
  686759642819958082632186972065984752566343923269241357396089125666145560119635883188392741932707453392590731001008775151864835214093580720497236571835251042411009791032168163992868810545311688544582410130747140445743651902241345418299685637880941695795391554906551355845147862871684703208150159598468688803052917334222810323357683775627250425263821384627803358404291450894457891558315905020655519454206385025738655,
  753750125382524834931341043248989207472939751589706835350020894662187633069761206132529729601752607541147124710967842392045836902627425240355730909807795238694123426100428225092075880220563329520806691723000793012972531404673027689877078918749270794384199084833887667666519163226108872797625396237238498220279285336957805637265742121650555501474114977118571719267544722477058722079181907906486206910257026300007443,
  749656256689790921611078438505896055065917611396145130096121840660832304055771835727447851390465033132635145328991548073918813913823153466702898572231385758900020142480075073518635615262793866433767916975813430935442586376014080008065870933766290981782491728161603443721064705032339060701613340347987551681402602174232506501719071571512078088899026163442064693181579232057488221135495641574841293204527112500615385,
  1228708516314623078599001462539125623647668534316190799001717206496113171129417026569911670118379162737360925515661299375091241490175375527146423486103678674412900111322136938785504534691522664233402941865392710226710126713371344896015119828205846352562969639161803423285037304707226763068167671129490779354427418573238209027871240551556046797467632040944890353677000621941960834726106879643262750168407748111458509,
  650940675238359484187608078475463636397205720318577806727740120848015146043089873149963154420261250697681281680339010653014083727527604071664794168423492067713844667589518566926964115454028133133060669480808022654158672105078237226112315776570563316220912512813731799258853103114755105696866875059828445858073171640708654495124972032588091471165450125935016241171821234218571876271406009875523433147783622556623029,
  761418069722852667923139168594956314790466578863736934619253894724288392725486625349532107934176821979819624914530217993609125749088438469737540786442451359348784826111899099625645118649375829210108458637892205040266083995351177962751146634914866197371766959652017139697074143308140739998867661736600422178865896427744770823397448505733097990493800290073228107115280711425170950169284213044405681893523587057188209,
  972637522279560075837987736836850098570723327758158017307009905261823047135710669174171672181417155727069854298954911936424347057386490118138714341515168538619275648581194411135825597238755829192795312334136031143711782563897881609042676952506583731671619722662549805083874126812669928820633666071506557083240854973275822010213225742637350603256331588514008946211076931153053735933933404136711857394426357067945779,
  1225932766175362499566709114043116933107707785556199396339890925997014105826429699169892502836543028552469613386907519832270303213796877703450047410713162528165005156188612199135335734926935699312851774020661092016838928593920950536393011717500180889637925843350883435385930211916295431826670369985822878327390790139371561755055526835441825892013855932242470255610174116016773289136094776449793717942759877559457826,
  1096290837357645522922372251015024570518647196225888835677820941210121661954511555671262639811877275840676392206506730280160045001179376380561652931241993359549166398328875724470136483304237924052755221018890198569070922799683887404991817226250534144273589825875557742295168489907586206885504809735865937761279202295348457483568595439683665444812082484711453206500602802757026488824848325445638784901858499803546693,
  735191421561782479548655259942512611943143013371696780560257774975501852067926151664561914622802952207032955873838784576659461053801664912031758539876714230055812038368205958093547502167734553728061163845607772519431115886036711654804782386722917597050260533925005226024260247303019043352199582109412765576012493601811974606367954581697205528955369599705679795281493534625367762063856167817725161282463077651932428,
  671212597528099544150878351771928483290310799288399933165685422299927356628155839563924408210878685096288663855823726061544087174381062487554808867786904283545238573437523082570554176373535676456959358388596466461867038950785367748517093394336818139165534780486002163193353516416387617912101800495661978815904830371861739373131815099619289992639104306084492792915962221299379007712387138118433639278640676245578224,
  852067830918960472980594799197596052014311409146537080427316959100982406248643944337523513804127155789405644546282204047454269172076374573118259969034127534016299724193064823034628716523130615566646984837810129996805904415503178930097118340999073474382710117636955021212776220122498510957922190247817293332522104400190666921135481080893936016112110914444711764178243133350903988372574997125125652926993277442734316,
  860633502463107313662408288014066391873279992045336983892265308860295522287950589743870991741077051810722654593952553858494006076372837478218704710412114240274465571468388451655010131013249691727992076550820292617426529402274746073790667629807982649800148127659884803886155996438140306979681050908329125251447177711113370801050120571445578666993372718747003906959662070571240238174196342269942541298794705510900230,
  1149901526660480908202618147257181796037141539457058596957392272632307905953136601143366068528369078525544235176907633057168679028324851478717217795404684834244612994564699191555057327435063028201600172040836883123430556695032867102649898213606874477045231537550497184118301470199318637291210052017627028715988303470929984242242644763731982497725013005293422144429043923789562375167672693381934100511511309340656922,
  661221222885397714982198645549678874128097794492712395428757581195604626882347666781161945666102193256778162686643862512339801001234008343700961636950329863872185391767811602072792732398263124959293076919404]

private def model_packet6 : ClippedChartReplay 128 520 37 4 where
  core := ⟨⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords_packet6[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4866478813287/5000000000000:ℚ),(308020513561/2500000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(138070285533/625000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1438966789831/2000000000000:ℚ),(329840312203/625000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7988893299151/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10674506800889/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433477855281/10000000000000:ℚ),(2019400544561/5000000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8516822944797/10000000000000:ℚ),(395715801583/1250000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(697332943371/1000000000000:ℚ),(329840312203/625000000000:ℚ),(247114899029/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(6507475299/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(-111946338559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1778516434147/2000000000000:ℚ),(150227235463/500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8678004648201/10000000000000:ℚ),(150227235463/500000000000:ℚ),(247114899029/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7399221475419/10000000000000:ℚ),(634132183623/1250000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8250693240447/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1236139472201/5000000000000:ℚ),(68824027301/400000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(150227235463/500000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576084810359/2500000000000:ℚ),(634132183623/1250000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(440510528721/625000000000:ℚ),(71518301931/156250000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1439238575523/2500000000000:ℚ),(71518301931/156250000000:ℚ),(964688500313/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3793269346999/5000000000000:ℚ),(2019400544561/5000000000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(71518301931/156250000000:ℚ),(132549331967/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361440692077/500000000000:ℚ),(634132183623/1250000000000:ℚ),(196018017463/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4131535110701/5000000000000:ℚ),(2019400544561/5000000000000:ℚ),(196018017463/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(150227235463/500000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530469398747/2500000000000:ℚ),(634132183623/1250000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]



































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP127D40N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228906074487, 10228906074490), (10459437079559, 10459437079562), (10691579667199, 10691579667202),
  (10925320797337, 10925320797340), (11160647726304, 11160647726307), (11397547995876, 11397547995879), (11636009422886, 11636009422889),
  (11876020089349, 11876020089352), (12117568333071, 12117568333074), (12360642738722, 12360642738725), (12605232129332, 12605232129335),
  (12851325558194, 12851325558197), (13098912301143, 13098912301146), (13347981849190, 13347981849193), (13598523901494, 13598523901497),
  (13850528358648, 13850528358651), (14103985316265, 14103985316268), (14358885058842, 14358885058845), (14615218053893, 14615218053896),
  (14872974946330, 14872974946333), (15132146553087, 15132146553090), (15392723857959, 15392723857962), (15654698006664, 15654698006667),
  (15918060302100, 15918060302103), (16182802199795, 16182802199798), (16448915303543, 16448915303546), (16716391361203, 16716391361206),
  (16985222260669, 16985222260672), (17255400025995, 17255400025998), (17526916813664, 17526916813667), (17799764909001, 17799764909004),
  (18073936722719, 18073936722722), (18349424787595, 18349424787598), (18626221755262, 18626221755265), (18904320393124, 18904320393127),
  (19183713581374, 19183713581377), (19464394310129, 19464394310132), (19746355676652, 19746355676655), (20029590882679, 20029590882682),
  (20314093231841, 20314093231844), (20599856127164, 20599856127167), (20886873068661, 20886873068664), (21175137651004, 21175137651007),
  (21464643561267, 21464643561270), (21755384576756, 21755384576759), (22047354562893, 22047354562896), (22340547471183, 22340547471186),
  (22634957337235, 22634957337238), (22930578278854, 22930578278857), (23227404494189, 23227404494192), (23525430259938, 23525430259941),
  (23824649929607, 23824649929610), (24125057931830, 24125057931833), (24426648768730, 24426648768733), (24729417014337, 24729417014340),
  (25033357313047, 25033357313050), (25338464378132, 25338464378135), (25644732990288, 25644732990291), (25952157996234, 25952157996237),
  (26260734307341, 26260734307344), (26570456898305, 26570456898308), (26881320805860, 26881320805863), (27193321127526, 27193321127529),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP127D40N64[i.val]!⟩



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

private def supportWords_packet7 : Array ℕ := #[683368729781883571860872041533616507404469917070429378129954411719602509876021337566762396214433545248167425485621716130302420354125913026273133999975906916064609653386783526830755335417957366290177025897864990488727558307723606093418452676763825763175344969308264726661382371644234280103510991791753606520297664542702786423441625879550699818095344224445705431216401450985471677832569657697876094707080891466817116,
  679767836261799268672686081210175353158048175959222990545787237575122581361316167087368229323951168255153162331671748646666753496251929622241933882503354941086951695889817772444765523466627027346860419602896653272857838313861095077131302787719332465765851808747558561209964448528021171943149298598878956938989739597498708761799145042816051238352838943180815016387087463680049987767936508239866087791530300885541701,
  1145243342329243651512488029239674262761487907888741577088868374213867838009849007531442986881245653353925362821656512865777798994820174965482558525975099035756749017114908792037376061375477866747501405277990538392329697971057177374732665306383219432869908742514847438681963213335582098601593843223605235551847587381810225442778684003897532786886767023966880629023742830848347660094062638703656997571853922019373203,
  619971013287108086913444339908212326202720388396721083741742256544659063403028206326133476645589357450992414202368216137129170314155669960917902002973947861206843838891122371794312474031258755500298663177246186149510873746684165840918878921578521373739348471010964377431313810306732416175207956478487948674544984470683351720327027817540931061282905374004017823227552996899801417488515728564730940206336929851406320,
  1212818612209605003079127991196083765279925988800647240483382615952498014460613243609432802332620076745176337928187509862558137543667060386096290056061573647876681199345500778782318276151770281189364919196273644056118911324910688571635265041319453430255728919907962421734134595632799004722378775367944991896751376706414557990141074426621115483695289132044562865644082367252644513732668615086137217444214934615272712,
  614014989386435623229728445397357007788009628061382230775651143676052831163724545933187614512446305414572538875990576578278929980556535522861197660802275129650199001716617716458104998879100145591165209620844226776229365335983241884642369103989163293329184997593473353011221694917786826582632384211026268237446232211577341768509115547800136115655629887602035592046716591511763008655072702276243842513222092816492856,
  1023884985566782480470011492740134126981093209257440952463996313963949055449151592500697572592242294653535142389734682163014408286821653502894822169510879791175407575646651296104885892941720422655178528152866456153860800659820250761627349860713923274911300363424412820542343112764798927976932867417178872634766469168877738679387985481122771377092816909344889009396585056229106011977794013974166556535973768223292375,
  1011855985123949288135324191655895838243188510661915117980215637979864004193694013092851076679580261178752121857719457372708835376202039169632981447828797695855135243224654658299830832241612665673341570870917101512470264500282233169107072958652339458575379957146002844116153495059043115340999072292501913609890241409535969447566152785927090903660128383087856836373357267051717360587333866445634390625134289044535434,
  1119563123660810599154661814805025207295833474387965063864579243016282109075582078243276974297050274927088548408637114207132357155373689755971298640912826226590297565065678640456968423309439104749523663352658907928337623737485883955809848250886167633818094217839742122165794162223044989587629347505723948202831545898289172003510212974086399825966757151007804901015104945512399179862362626196851464049959955350294104,
  1114160210011174008237476655452899115206927231186487597506295320508949689366495270863845447117700936709449266159999590069711568772896432965921948136679280836118147983422108192507908235549892824533165870657087537385924795918128711369426217944707382794041099704941012365437487229309185867973272164352098729399379707003659166337633381591417000956535247887337195491768807268195377958086471228552440272687725726938926570,
  614387092309083113228711203478618757381105221865315212940795744914026245396598102509613764137998178628079578504756875818502764239615973073780626267035213766728267125217491188170944624451325513151743824570881624437718212396845127182211199343573864104831608384987452667501369807706186574040615629355160432348615042192948110264575041641950039748973260929000856183649709658423566846357927789360203498450751899959175948,
  963330188010840608710949615952363413845408671911814208879126679491710704698125493663076976024342415932048074211321194204274751864166381379395667823720833813765193904394081190783471594182782008193700112883205864970666680329975224315184586200556181145390502529604641052285682496754480033605477133159896577154947687653907233271392401402856757779875641097572908658999981767862864391553064443055571144261215376899280993,
  662663052696460754428776170928740132953974004304382784542346706220466787935675556809434742510459197660339998773659529318714147992368798611334305907817774682183736550673250976417447929267324080722550567627341862772569493653304103215485194100376544569038158652623895690075710540258522340894237283567829004536570086584591358542680576058049839753239700054005709957764272343528527052370844015253191861561094503422228954,
  1198163259346880215819988581093779869585340581627498551168450447943342528029228654378949587542123809378392204220185865137490545800089794801220500085545472871613910973485778179014529769946440441566039771936322543559376285591612803358054526613843075976241223386348725663874515156023936909883968474623715678057884107412464205821869850198654968916841716928335103446516157450819118850774924054868060217466681326085185155,
  1159386538358474518394063791290815830231353720689817540820425076190828966469038300581276785450146025996902898206329611193262311507737425179491244895338469653583311442723423849094230388323538501032743715863096303172850911361993435693298197851858972929328882669581774180171727315743391155424906216638123115703501225067360778268662395711204798032000938135445518674690049099528514840866236605411155416584542437741474977,
  1188443808066659434918320642604437490399333584719659776792372622278290665419683889023205863135015269649533785292356367957740363545404437702123927904401072418918778025926252106122301907430269357868580969457176057033701906393552533594067835562773261469265700024578973241343794659739100705889533443954935238936654419824397748664785864092285103305898347894998196105446088775797265230539280221822431126885834205194336829,
  1186498614028764142416210627927220050661825155924391400607725504850556109631649963312022100722555009061553738720757509373115348456662499707429805642724424038498945422177722831120048779508233708896115047975756210154393679110453704822325901880198531652414267061325734657026092371223633534402682370096371172952938435979222815645177120441839410979108771635815797755956303551459974133614050445007178093316308342097651010,
  1204387452155707104168088976036844605525427522427429727194800822524055032552847440111728121935676625323464165809486823652568074095686598950934027385694137909355345630343038386499222048307864168012052528972668354130006868115489786410855450614837766378908853200121677156298493509497389260683461295103174345900988178576341674223998548707946206124034923860292925757060986757924436558911592406017308017878724558634619023,
  1084187206955932009343894099359195094642517323003049334322751972787155745818487358451692957566812681232863414235286727955837311235758922148461511905492860946602787738318510435589109478324062019234505474525131959518453507871158747412896739515579963869014126242225949768427324235354085597410689972619287967111166368781636303682656975472632026734111870278640048963770628154083588603545201599496535008820055979950731859,
  644988079668626899674487730780963900008827393305178509777649319284546606798276937075067988390710328673812642461677881867709819464072680664962071373636058912804404835931196941540351844979505273374689231013793359069509745253959215603256074591622487387467223297533619479032273430903276037187676514820591058306526623747554094761836674322232121650660684549097466948935459589237618406635967744056284556502068009988062522,
  619398894796181996883366690072808527928281930065949290877452667184455034261604460713223977836154407994098893037263269180030615584145291248735696233186514399416047850295476408444985067781422991683939994642889947279199284657529943495611113825121117778639667909438725297509319710992987695925107405594834760715229312285521518104097090143780442593473905901311355918780853914258390349815782591862908609677427880896111932,
  790315461249625292110654373523788517614818427651125426365315736671622761455349229288177280380848091505862532789862892885462088473872502922032897819701564626767648403516449638977304911363003580118014166370366265457813241910101221303489999596316596848583351133461785272331875553634399904494856364565005207223466319004758086844388563775310867500799858486890830848582723786256652549748855055697062174504882340083995076,
  643929633208337499174528053789579842190984821687075708671321313410777954600118897467032008714849442951826365087879711543214198561087220469316017272905040143024302484051656091640648163345445125150459361259505292892069704941297659710296856090176344488252505512013936157665175205258785877490438229891251128797049077443696899937844987497599588279758731289132425359649678527566045413327478274762109681896882461350119048,
  771250419765704664145034913681522984387681530887526876198841999441372619940544765698286224489623702374626756645939888618894242964710485885956765516270189648163331418678126135932957277929617790920719724653439972744643908735062667953124963697097627878200450867771042721266029258256754148939721080916579368618194422997176577153974726849178004096446128965756637482863819813635109427081881223250175585955938797775366345,
  737494175954188704951899057754036487929750422468693505828723583030529435251748084611868481943046414384309709191209721804129098784417926819999110350991644681080994275985478163364194122285987251944592068131164455194959835197216620092648887778711311854180411960536313214708755190367700633528906453692633357159433489892385261006001963680880132172564554567355224547590319226700059343653272934791715888766426622350684976,
  1011086172073945166570171957171086762449838165710745903988984538833056322298177390209314495002698207097230240830273396320090495715474951785871501183649418966045037040986712280063018751464947019680466118549373330318214526584527528863548957207980852395712019267464171640570775265623266069125983546835266486893683668567121254175771120583249610874565736575449862013499607591096481877630344460937817007158044736051658745,
  723081462918691692674715022476769800010905012853762517520903206700846327107460171010699939252101529536566102511425147719034719215901243374768618658332526158623745348354089674921952935194491603716341404534566184144342952882838923278811606653282208252644663244041239284812852968453418862080096977674258226044048632462528463998451010495743949074387035794458507098878202504113259939878798359154545999973062275004401907,
  752670783687807461865403829920680629889400825208179455219814284997118767119308581492202866356617598475101269760870827033378960286276848260487310720717722969493995801286790314010063924000523274552224921546940369924710547767120016345961269586444403413892894675774089205042334933380600575069757053273175036211878454353349515148223324648714632201350428930214245087527884479805141217390042687335032790842426572867553005,
  642623512751475250412109827120989370510022301724062252211577457943129787248670664289871320910769894277877723982808985691594977347285260300092817972317760033781758805051265399380038158243293725241480329871970868379429810775254450782822131501058459996041232507225852496731191362333581525004948937781658862556733967430676973768830887070327075219048335401117324482965950999438779730647887875082764313701240196530199854,
  640378614432704754039044547663870750249311571698948609655906525528248721473962094138397353141153059548121802484006043783121871812163091311467311410394049590376232849245148426706710029956852193357849703207816255225870901791889137675496490871408805194719805206125399749344157457288688319823205629536190236214922587043393124931664830356488800468669400916967231432594989584846515800571589141271044517131781503929699231,
  895408176826813014578642350633878329210986504551556685853994150233619826574282661841386239575233845288035094005742250984954551756546134707341196728031436662456005707128722177479989250592282712166241775983904756343407468138452670165828278392303975866584759232916959878158428760155315035626465108409810791741477270662818549786380689681793035716439948161953925822380832250691129273902011038092201272200662709093233914,
  653154843550267133915926716312499944820046356045499965360074119552987916074823492610818482495769993839097435823359173671560654563510618302134524659968561196342027669022519679227054044920754692123637105321985376647021578026104873643225673372312325923475377598953158669416913000131158460649411325593334001629930313034404316751014192901692386997463085599247210543977031156479316530223500232047714594129548822660188893,
  794299387875697541290795904080476041725473955443241106782841274627082416116188809994299202018609314459435913695046263524860635410844068706175945203869677783460860373884187134121757997793415456137498339287820481081082793923617407259416955176936053340739244837120671644454927657464185324458025334319011226527032898138994007156302404907480243111501827234541905672764645637346601732471077922740417390268755539488936608,
  1045510236585773129955580992112452890502390468275460346466858149488338623475291628696406985654075644814069074581052851352690909952624676181205829926649061919581316918360820007298813443135599011653381175037634656240471299125356856571100608852110635555050077278421206777913941931060397385656015120463717803756867832926124908875849342392582027585971450393674682068109894392164837789676363462145533942770826209839059230,
  791892073581223010214762393540484960670172722561818813360181878474761093416185082433418360487081118191350001284923858116365835634824997022089693853678370740919521330593357363378553655607132281585586460757310502910769166125086390259011969053610304981329829372813649471732997810682883969102754345210659394736386167271636090456019396496017845483734429776491390155355933645675970063878661540712532330235805352604468640,
  93173497435902890140280863050175464022528367177218600916678566407692081415263412383145290773131511271632661424507129079636467145112441725953278598836394227]

private def model_packet7 : ClippedChartReplay 64 566 37 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords_packet7[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(71394701679/156250000000:ℚ),(260017393927/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]























































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113837847004, 10113837847007), (10228077524619, 10228077524622), (10342717343856, 10342717343859),
  (10457755635690, 10457755635693), (10573190750668, 10573190750671), (10689021058540, 10689021058543), (10805244947890, 10805244947893),
  (10921860825779, 10921860825782), (11038867117403, 11038867117406), (11156262265751, 11156262265754), (11274044731280, 11274044731283),
  (11392212991589, 11392212991592), (11510765541116, 11510765541119), (11629700890822, 11629700890825), (11749017567906, 11749017567909),
  (11868714115506, 11868714115509), (11988789092422, 11988789092425), (12109241072839, 12109241072842), (12230068646059, 12230068646062),
  (12351270416238, 12351270416241), (12472845002130, 12472845002133), (12594791036839, 12594791036842), (12717107167574, 12717107167577),
  (12839792055409, 12839792055412), (12962844375053, 12962844375056), (13086262814623, 13086262814626), (13210046075420, 13210046075423),
  (13334192871714, 13334192871717), (13458701930529, 13458701930532), (13583571991441, 13583571991444), (13708801806371, 13708801806374),
  (13834390139391, 13834390139394), (13960335766524, 13960335766527), (14086637475563, 14086637475566), (14213294065880, 14213294065883),
  (14340304348246, 14340304348249), (14467667144656, 14467667144659), (14595381288154, 14595381288157), (14723445622661, 14723445622664),
  (14851859002814, 14851859002817), (14980620293800, 14980620293803), (15109728371198, 15109728371201), (15239182120822, 15239182120825),
  (15368980438570, 15368980438573), (15499122230274, 15499122230277), (15629606411553, 15629606411556), (15760431907670, 15760431907673),
  (15891597653394, 15891597653397), (16023102592856, 16023102592859), (16154945679421, 16154945679424), (16287125875552, 16287125875555),
  (16419642152683, 16419642152686), (16552493491088, 16552493491091), (16685678879760, 16685678879763), (16819197316290, 16819197316293),
  (16953047806741, 16953047806744), (17087229365537, 17087229365540), (17221741015346, 17221741015349), (17356581786967, 17356581786970),
  (17491750719216, 17491750719219), (17627246858822, 17627246858825), (17763069260320, 17763069260323), (17899216985942, 17899216985945),
  (18035689105518, 18035689105521), (18172484696374, 18172484696377), (18309602843233, 18309602843236), (18447042638119, 18447042638122),
  (18584803180260, 18584803180263), (18722883575995, 18722883575998), (18861282938680, 18861282938683), (19000000388603, 19000000388606),
  (19139035052890, 19139035052893), (19278386065419, 19278386065422), (19418052566736, 19418052566739), (19558033703970, 19558033703973),
  (19698328630751, 19698328630754), (19838936507127, 19838936507130), (19979856499485, 19979856499488), (20121087780474, 20121087780477),
  (20262629528926, 20262629528929), (20404480929783, 20404480929786), (20546641174017, 20546641174020), (20689109458565, 20689109458568),
  (20831884986248, 20831884986251), (20974966965707, 20974966965710), (21118354611330, 21118354611333), (21262047143187, 21262047143190),
  (21406043786957, 21406043786960), (21550343773866, 21550343773869), (21694946340623, 21694946340626), (21839850729352, 21839850729355),
  (21985056187530, 21985056187533), (22130561967928, 22130561967931), (22276367328547, 22276367328550), (22422471532558, 22422471532561),
  (22568873848244, 22568873848247), (22715573548943, 22715573548946), (22862569912987, 22862569912990), (23009862223650, 23009862223653),
  (23157449769089, 23157449769092), (23305331842291, 23305331842294), (23453507741022, 23453507741025), (23601976767768, 23601976767771),
  (23750738229687, 23750738229690), (23899791438557, 23899791438560), (24049135710727, 24049135710730), (24198770367063, 24198770367066),
  (24348694732903, 24348694732906), (24498908138008, 24498908138011), (24649409916512, 24649409916515), (24800199406879, 24800199406882),
  (24951275951852, 24951275951855), (25102638898415, 25102638898418), (25254287597738, 25254287597741), (25406221405143, 25406221405146),
  (25558439680053, 25558439680056), (25710941785954, 25710941785957), (25863727090351, 25863727090354), (26016794964724, 26016794964727),
  (26170144784491, 26170144784494), (26323775928966, 26323775928969), (26477687781319, 26477687781322), (26631879728534, 26631879728537),
  (26786351161377, 26786351161380), (26941101474350, 26941101474353), (27096130065660, 27096130065663), (27251436337178, 27251436337181),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP16D5N128[i.val]!⟩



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

private def supportWords_packet8 : Array ℕ := #[614205949192525388197500339857614672980870892409426267104611075067080848070492253554367891133768024271141982024264681371679390334168491517896750306286792608648273040467122361795850738751341342998316967293978079102968177605679065514211687161864490402915384176598574400348262072084618931047369320683218086493457983023165262607708483330641613500783088514365309367706155873085325022490753963635593022166731342473935398,
  617822822996837053040399355514536357718173965730601536741680107043480535262447521717280065049740201458977856435014588436804602548777735269363692550130286558238753377763405993722983925676863935161217085304572699577903500433931082804407535957765219447716909716379969284820781572217574714680015598069094381554223123028130632494796707028055580711891182393770675150831644244267556953494026917869979872863544054431848917,
  1142044778633319296145675805463122098525023034954495427046677643646602344602242520680033981408869166752787224553963931579021850749334466945542704656021405061631818476591130378339916529389599791813926029949969100142548834792811179586472166222048418638638938749376891922899586311213806531770755604286984949066109285513167019687684448779942008124519955696447201572480734950695040206761602327760823527570915854248151254,
  1192309246525992633483966881727552321116713316011227367327738623752509868236353018542815397746025399482812343490108337870163267793839600768416831068879940744875003912165558241389042608616044615445611110054657866250850054800813111251599271557488170419288469917753008287759871085597057786058758716692251175429162996192628127201353509938358220413489195388982467155332751229015766560294903637094639116502777229378198512,
  614416054022477064091300863667769569803271237289869247624640026545330777269031402675884352216839983229256141838183309930190678100622966945704373632837619872688597228412052683501266142667161691060613125686589099739783189947583044575542056255912848481733248237650969453342355184322172341298145083942757281345864646960189580092202823603151025523710169267295147129162942584427023265710944393747241973559955766078825895,
  629862348270642423228159134864846638003890268948678442064923685193010522650185993144808316896605751947154892948116609780299228657043092773253360528509578529165042873966390714380497379682641358797675148765203840259624074618990493776415916984290209857987661442168225838167131000694395548466459327467535632087215978309988517248779508695665543390945996249057712427034236598874366126884107802956264073965148054461130688,
  1224970094462119242098534037510944237079005836634980364353975496508936579192796486642460431587584075063790017054716214178859516946059372584793590128970341473090290001901686821774717732582004930819805999443638473957359289502043464819751465073742772336715392489858585593139921528913540157730932563470794874167587121182397177230561268242741913657235700771146390009634504329670011385505659283014850945249847613763569813,
  1214181334332860221492344928315725004899027401381661678060679828203333751774288660008148332108840586891935482527267991864062266139687046131450005689411172159915814211298120641011613796830002915456914744302144946280497161639806873154183496759683904226592004372112704514375074061604112403973212419008826951729981737218329045581113332849142456959937587630653929883432162189680856472872110996597228549000223024823568000,
  619255105648204543044116414551293360456775739554179532368812580519185958507894099662497901460106001038121294657722739666112706192924421214825929320766405253802766228808421670330002901832170573132864012877307262800326206366164640558824677333980362214357283306571510200022902618433650975098243543758179102887183564508770079640951255489356866788468560639319685192118889522793371821675345427206790735789258005610263300,
  614220547432190687890315312258792070268398012514689537157725299934669752023107653117914257169270672568937770937808362397118035445004231244250759250681299185416433422720160542230116009151188283022719201899211809110415479894877898788928261632551342976324539962035586049861484689953376081988348711773820197222243713875155731259005320226647245871221231885473530838066481878659997995983963967190172667422213142803492524,
  667624359037685334019561827294924812210381031960739961884875348619657058267371944092276402876861891200954639513411310192654943700352557123491541574805454533544799206378094888052203817737454744053805477478591802970003968211232051852603438417109389793444919101900288468771677971781042444867539097293153676804425699114787016756042287857832905213565626354375668568256095483675217354743767633010013257317503516287498937,
  684238551025560464784234229693806067777770237081303033203548774141077700418306188254033387715684355662786657324330638775299930563015538988526123524106975618135116688842171028945667340556565433658068967075774175563134359019507462538536351789699977162586526136933252880860412626504509973223691839474532512718173398525793864836770775519628907556231360750741125596898377993712420721421371759110941229187357458910837896,
  1225715651742549283737710101271450177860367329843770647175756486495167468116244751549505755057874986561206334851311696642570112712867165199608886287842009409672834105904351665086795129645258074570934977984279816756761670768638193009162263567151536661385670285947366014146695628412085532011340589943378699195275616444860509321156025661155499469034107826973955834780466664645156794323472242553880573681358685617275209,
  1196439227954239864000344789903173053663792240902441586306213981839939207263059108046798797726395667905203637723171428210288990428515971955177267903347505871834230656354976223867526407423690657977158202328641243801881618184288403929251083664122421363560723110261710534432186821871655653613896433818083920383200811910681752115249492063804336151628460926485831306025381491833793055003878796611557608490286076864144183,
  678711226768336175884626867641429449543663710016194097143296259673196233973587308746313239073065551804821530950528071871082164829185407403933673617317500278082254394531472747184212605546135974217601068994594729560771916330426918073830968376937687764126625426977193128321346523035273991447109755716874410048399768695615083484137249579585095873255570763987842560876121158749131671696271943219368759894869864144784045,
  710852313281231186447150804144322109854087298370385169125980845014818652878589142705491862537919568171072636649664514519685336403322215380823644777304691866787687332498521979287672177771207824949516933669219810699597550446363298977468503400688289912473178641384498210293941373373875678826328163412062078798947890012113260378614785837994405824923803023086772894288164934914254363266434781852579600917996051153765027,
  1117920657987094936486554485058280430539236047897967006348907951532834530345916310431527259829655715131904498824839681097449288127150051046905659446238848156502325337342864777667797009387291924544549525728727506777593407764314898737356621369091431274539117134048752919230636510904278845440149432281731473686011648376917670429905819467911301364044608056018285566213914850827319887077910482482572354773110108781210384,
  1033889574683404444412240736676584759313775378590835686574499030444230661117017950331946373277804184785431204814391249703866194522671609007856725236191723743628985331006058423790202279698131122060645201707368739578878201846539177210049851981371360682999773425960075045249630476655235496088349116195396372927211165476440717340306952797864726901630287229348342146668041367890627170884171033709775255313703523748788357,
  1008743980668787529572913350835303481128250009897218086692318868067583543555639596808574436755418929053382432662940840175935774858672415616281821875054278913551479191897215870657490049363530256783385996515501058174079695775282238853285748890437266642319278255778785270860371375123832096113688862198356293235011132672177866947610048984834907066506565950757888528181926572409077350543491458825014502249782194961453913,
  634846945654398710656536107504972865282482400259047332482163393784859307535556702090987661527988470194246680581972187454387850297255504866514931044903514426623703208842665160560411618939018221544124788561105322802676723436522547858547902008767446402015100533294956180220234115362289011367593350297317803863325351416926098017133730984309211145280483941097679972527452509001641674541264506616103279251067874989784622,
  792122359568613274570161970544856338932291775302684405812380434054569446424231486807568661695201448036164642652906134026645863125398796346616027572195277345541140123439963198778696717594028667985461678934787241211051241312069965284832948128017925734250195313617491195561801436818876786439531442598237586766533557398407500932257833133607399652557354813091528117657817750018193304886121621176946704238976032431334463,
  772186943555695682873855015101764539992734056720294947323396507144006008324192835375471802237264239422331632663607583444240693142185544615797913040219106944548733609686438648808955523197792725035512689005857711267968131261169525730585452800729159177450621133024390493182967282059564982490307833823113405870817081101462941331178954606286860846703583665511112439084233805288893427428489402380410656332455944600201073,
  1128208382793574393475753299284316704226300143433848972653309127258090682522680482559297548868421248877359017300964531975336364677581832368181532268024821334567748661124628959326007204610761112787546184098824808421396404758609765478457298408296923676008959242362791272159136390157668290673883371491945432080691921533707576147278367965822550313157916489881101788920711368987337819848854533554070555586010123001627076,
  1228686030158408411409685886394523599809112770442159873039906557244617080578767679968193866648907166280209368052189848143677988883108088058045212308836607783032360531984903520903797807323715144538630506018323611189851564988570342818689445527329294329488998682144653204473816196946385664097755127211036816111762952280238142579109243005541837069477099708485895764317558388451548427092739666444892497544990231390734196,
  988835008134915071419968251482487697077300084662066557195375946944850467867019107950674061419781376880243790015422741151220149371216441745546775635328788536030564154843727579335453009602768321796084732928525124020524757097515545535419320066376685860335895171979403013915504008067193507331844435021423188395585312719607426255261836402031693173429304709675213730494728502945966526666150435043917863965808172347891011,
  798253812257503213996611568041032890712311848882667076061810423703929975806017721980176666611792126439426718621257672885118094257326177128175033672163377256630847633435566891492079151787066863036385282486073698720636061137194772822252329207534120546372204364882936831977233887854144573499695210328561564509501338564325568086206980228523279499670625444964256003066679556922526878644580609850507397778944594803431229,
  847166850298088244140273893105928015611379778240228598763218917895953950457477795544133305881258135270139360078369951175845237250615190294496542015665251510510119301673367076192867911666713181777114123159872272974449856571750915663439133451068043585549788660297205989005576758006627274114108692477069221834503101257579649817375318417825350885174999981198532190610102377439802596076438880898782532854433225959812416,
  854307885971236609399980433382770373169569653748222579286116987623114689321662037010397835864792383234543209443417894703243647166277208669047698433147521681426740647666253754782867537676599120446383958886290692820097177226900515922077797030116157810052943867034808577203863150481425402750400616166827034917107237491382838229910314411366663010148539986008243046120673622878910350499231679274563271061825277465406133,
  8658601032162907862289890718268353674359085246631036186005324656485187680222705957241718383476366514237962252598660590695906501136101531215009410325262684652881772190369406958040035]

private def model_packet8 : ClippedChartReplay 128 455 40 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet8[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1331286496549/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1219888528027/5000000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001079528149/5000000000000:ℚ),(6536494099/15625000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434977075083/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(535576143447/2500000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(287617124439/400000000000:ℚ),(131233723627/250000000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(295481455537/2500000000000:ℚ),(-21889834089/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1219888528027/5000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900357686857/10000000000000:ℚ),(740164576321/2500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(878282878959/1000000000000:ℚ),(77934087541/250000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1478167079879/2000000000000:ℚ),(252447082833/500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4267577708579/5000000000000:ℚ),(77934087541/250000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4345930306757/5000000000000:ℚ),(740164576321/2500000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651284166539/2000000000000:ℚ),(6536494099/15625000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975342633667/10000000000000:ℚ),(131233723627/250000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206749835497/250000000000:ℚ),(1001199995243/2500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1899800427299/2500000000000:ℚ),(1001199995243/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1762598172413/2500000000000:ℚ),(1138402250129/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(1138402250129/2500000000000:ℚ),(239316587437/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(112903933503/156250000000:ℚ),(252447082833/500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576848426359/2500000000000:ℚ),(252447082833/500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(1138402250129/2500000000000:ℚ),(249940626583/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224427764023/2000000000000:ℚ),(252447082833/500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]


















































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000

private theorem exclude_collision310_35 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 35).1 (representativePattern 35).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 35 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  by_cases here : p≤(497/160 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply Hlawka310.collision_cases_Split35S0 p K below here X ?_ failure cut
    change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,true]]
    apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(497/160 : ℝ) := here
  have above : (497/160 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(249/80 : ℝ)
  · have below : (497/160 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split35S1 p K below here X ?_ failure cut
    change OrderedChart p (((1740731983/1540700000:ℚ):ℚ):ℝ) (((18513794583/7703500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,true]]
    apply orderedChart_at_frame310_of_constants (a:=(497/160 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(249/80 : ℝ) := here
  have above : (249/80 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(499/160 : ℝ)
  · have below : (249/80 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split35S2 p K below here X ?_ failure cut
    change OrderedChart p (((291254637/257300000:ℚ):ℚ):ℝ) (((3084356037/1286500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,true]]
    apply orderedChart_at_frame310_of_constants (a:=(249/80 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(499/160 : ℝ) := here
  have above : (499/160 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(25/8 : ℝ)
  · have below : (499/160 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split35S3 p K below here X ?_ failure cut
    change OrderedChart p (((1754323661/1546900000:ℚ):ℚ):ℝ) (((18498477861/7734500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,true]]
    apply orderedChart_at_frame310_of_constants (a:=(499/160 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(25/8 : ℝ) := here
  have above : (25/8 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(501/160 : ℝ)
  · have below : (25/8 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split35S4 p K below here X ?_ failure cut
    change OrderedChart p (((3522239/3100000:ℚ):ℚ):ℝ) (((36981639/15500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,true]]
    apply orderedChart_at_frame310_of_constants (a:=(25/8 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(501/160 : ℝ) := here
  have above : (501/160 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(251/80 : ℝ)
  · have below : (501/160 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split35S5 p K below here X ?_ failure cut
    change OrderedChart p (((589305113/517700000:ℚ):ℚ):ℝ) (((6161053713/2588500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,true]]
    apply orderedChart_at_frame310_of_constants (a:=(501/160 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(251/80 : ℝ) := here
  have above : (251/80 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(63/20 : ℝ)
  · have below : (251/80 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split35S6 p K below here X ?_ failure cut
    change OrderedChart p (((887355589/778100000:ℚ):ℚ):ℝ) (((9237751389/3890500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,true]]
    apply orderedChart_at_frame310_of_constants (a:=(251/80 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(63/20 : ℝ) := here
  have above : (63/20 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(127/40 : ℝ)
  · have below : (63/20 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split35S7 p K below here X ?_ failure cut
    change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,true]]
    apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(127/40 : ℝ) := here
  have above : (127/40 : ℝ)<p := lt_of_not_ge beyond
  have here : p≤(16/5 : ℝ) := hb
  have below : (127/40 : ℝ)≤p := above.le
  apply Hlawka310.collision_cases_Split35S8 p K below here X ?_ failure cut
  change OrderedChart p (((453871553/393700000:ℚ):ℚ):ℝ) (((4607388153/1968500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,true]]
  apply orderedChart_at_frame310_of_constants (a:=(127/40 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 35).1 (representativePattern 35).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_35

#print axioms solution
