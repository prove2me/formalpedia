-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T19:01:07.297012+00:00
-- url     : https://prove2.me/submissions/08e4ca15-2aef-4ea3-9e75-2e9f6388d98d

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
import Theorems.hex_3f.hex_5e.Thm_Hlawka310_signed_cases_Tail330G0S0
import Theorems.hex_13.hex_0e.Thm_Hlawka310_signed_cases_Tail330G0S1
import Theorems.hex_f8.hex_d2.Thm_Hlawka310_signed_cases_Tail330G0S2
import Theorems.hex_5d.hex_12.Thm_Hlawka310_signed_cases_Tail330G0S3
import Theorems.hex_68.hex_c7.Thm_Hlawka310_signed_cases_Tail330G0S4
import Theorems.hex_62.hex_c0.Thm_Hlawka310_signed_cases_Tail330G0S5
import Theorems.hex_f3.hex_a2.Thm_Hlawka310_signed_cases_Tail330G0S6
import Theorems.hex_4e.hex_ff.Thm_Hlawka310_signed_cases_Tail330G0S7
import Theorems.hex_1e.hex_51.Thm_Hlawka310_signed_cases_Tail330G0S8
import Theorems.hex_7d.hex_31.Thm_Hlawka310_signed_cases_Tail330G0S9
import Theorems.hex_62.hex_ed.Thm_Hlawka310_signed_cases_Tail330G0S10
import Theorems.hex_97.hex_59.Thm_Hlawka310_signed_cases_Tail330G0S11
import Theorems.hex_d7.hex_d0.Thm_Hlawka310_signed_cases_Tail330G0S12
import Theorems.hex_0d.hex_41.Thm_Hlawka310_signed_cases_Tail330G0S13
import Theorems.hex_db.hex_44.Thm_Hlawka310_signed_cases_Tail330G0S14
import Theorems.hex_0c.hex_6f.Thm_Hlawka310_signed_cases_Tail330G0S15
import Theorems.hex_38.hex_2b.Thm_Hlawka310_signed_cases_Tail330G0S16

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

private def gridExponents310SharedP6201D2000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231492544235, 10231492544238), (10464686876571, 10464686876574), (10699569437940, 10699569437943),
  (10936126978815, 10936126978818), (11174346547674, 11174346547677), (11414215480066, 11414215480069), (11655721388217, 11655721388220),
  (11898852151165, 11898852151168), (12143595905370, 12143595905373), (12389941035789, 12389941035792), (12637876167367, 12637876167370),
  (12887390156939, 12887390156942), (13138472085497, 13138472085500), (13391111250826, 13391111250829), (13645297160462, 13645297160465),
  (13901019524973, 13901019524976), (14158268251529, 14158268251532), (14417033437763, 14417033437766), (14677305365887, 14677305365890),
  (14939074497063, 14939074497066), (15202331466011, 15202331466014), (15467067075841, 15467067075844), (15733272293096, 15733272293099),
  (16000938242997, 16000938243000), (16270056204880, 16270056204883), (16540617607813, 16540617607816), (16812614026385, 16812614026388),
  (17086037176659, 17086037176662), (17360878912283, 17360878912286), (17637131220742, 17637131220745), (17914786219757, 17914786219760),
  (18193836153818, 18193836153821), (18474273390837, 18474273390840), (18756090418936, 18756090418939), (19039279843336, 19039279843339),
  (19323834383371, 19323834383374), (19609746869593, 19609746869596), (19897010240993, 19897010240996), (20185617542309, 20185617542312),
  (20475561921427, 20475561921430), (20766836626872, 20766836626875), (21059435005388, 21059435005391), (21353350499585, 21353350499588),
  (21648576645682, 21648576645685), (21945107071307, 21945107071310), (22242935493382, 22242935493385), (22542055716063, 22542055716066),
  (22842461628758, 22842461628761), (23144147204196, 23144147204199), (23447106496569, 23447106496572), (23751333639718, 23751333639721),
  (24056822845385, 24056822845388), (24363568401510, 24363568401513), (24671564670592, 24671564670595), (24980806088083, 24980806088086),
  (25291287160841, 25291287160844), (25603002465624, 25603002465627), (25915946647631, 25915946647634), (26230114419081, 26230114419084),
  (26545500557836, 26545500557839), (26862099906061, 26862099906064), (27179907368927, 27179907368930), (27498917913342, 27498917913345),
  (27819126566722, 27819126566725)
]

private def supportGrid310SharedP6201D2000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP6201D2000N64[i.val]!⟩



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

private def supportWords_packet0 : Array ℕ := #[971794901732771227606483315643845076782427511836527631200980059756623656622649778121320332488611350568413253449108977735117456114122059951076138477923462985779605015623984552971988788479143616127237778381418661303154872758318071617246350794312542785304104533895243324309562200552734984082865243675892993129277138886865657285283195955793365329470243419648702680456834188826004018020546848459366537315059640154499038,
  431337953561005926159640033568594440588725014823683342106236874181961909517461197995104993883962444237740187698194539318071495504195308865825173027430464946160004340099267506494774736592350847302981439357557436240088859474715211965635609934622813122157066573643573291607432970785073162156255368856236144285961590396751583133543774543498744376470761001065007798864663857673217365607555282361869080991988205762911636,
  898262446728338248021386176363209088946427676027032974024357563006074783249457483704482601522170864954764098455863685101415140832238891497127473815788915541065380011831337701231661151246725914124818156579255200175286420034529138752211151597676539624812812560481315381158899835259399311992889425462989206013862607950541474972795526920869697434912843469955124588269665871451494939980308350386523908383785858328315030,
  954768955031853330059903000215041622944970630999428510877408134552947439227080644418552910237849855410514981991573418178994079114900904784961454412300046113711908880840215318976845605471555557372257710260660326517277149020662760278794083383526738776908982199482147761471096317394160962267976222721136391303098828028609916409401964581007274236511378765559084155474752566412416081991480744945657135148873354525423282,
  848256753086303295330146400045836498609079018573557057062327865528047202453682317606226245815869887051368424874576189820404767407343027585766961916811533038987128204733339128102015346187370205154302294589997929578520007824651109617697241555076554549306503660288513213956041881585242516393270600944114712911416729660368684172404430612425018530507680810979291907757646641514798993613462968343201721973741557954471758,
  1037800292874833652412276950847384312704238861846006899657747944684718608650895540479490577694618938306964373247686803937378722081749219947873085303513580012249570045871019045082567505178294103121853749896057839854003363573662570248852240054646207516539098109290931893953301039370368584120537301220746324059266275819796725126922743629905265344299489945882986966315071571236616938155840612799841200196451206628134878,
  981967533459117854123940793420697830421803481396764204474770852916976524576670251250563738693051422515836383103152477043636312901565560163591938898831354566960888667996028639404088882536941360568503060867907997035412012253828753020278861051365560291447819114019199879567959190313062444439050304060183076321849665729103815571077802354493840181208650242957103554480217161767775108717029767344779433525436179566685649,
  949092779670295458369997167876742544946741101396483247863667255173607952386448194001315402805570418566243894275822496441947882461817734371895340407057151135780086914676531835300257662682964255718392210579453946806534906422202479969786359594587119019717009620545104990623027654445724125789806857380197863017216941416838368763189210063197111788382458677971789614893933737680306693796903095553310797057001435013793557,
  508762603505573209459937649290647370145834753984183354106196413909435577578040173556460418744388122694850951378114191843338748527518163322096478640806068365782787104652302225086652884501651332230071369796329622441608750407810285586946036886933010019656814108977738811485087897336917410390265780480467789157683078342948309287513888797025989885229144018210415613308019726539704742432159119846611919446726249433934300,
  484484035541998408493323429691260926234969639933584627227491237190220803693538608975476126633041354292579344512989961838457569504080177475520844357143184326056533437707478200099758542913325293105463682544154244771492872633352539806409031444755285865567088917057735074587639604698895287664360598512718523768506436214194945949325067851413798999836272953267082103493312289772747476904731344973007058120466441893774243,
  338733931351599976711997132758907852465482609590737497598740675173762249786170664077011030921344532537842062433031875676951688133844783959547284116553136343662560096217709605934258644005200768827761681694500416876902802949750419778577816120677494718881567389936199541748744925226964494682654162495347567161182972985852790831174412631328035320956216879851037093496935532223939902341452661280468184945525069363216023,
  690485199431407140728055566213632707603046849183454373201159767391708039634768793707119443053868980204799183271117441790640968841901850907045093964471597519490211649267156729894285223278800221588983982283913493109642043886749417512670965063290432565539707919880172889563083859363805992832790864036322385719630661632947108931718434636388301302690721167170475495467231965120806160705721969884712422372809310260978446,
  382897419733806162740113999108298037311996370441665548717342175219077430290093415051221102461604460161303567307027080775836320632028277752114308479132852528186866446373130417471655561633797097732903767026842494763605346048081260410065367024672712444236212923952657783219332906367798375186313847585581137158269960246311459896097603125621740971220866704285197396442352082836845498867591144051257622835442651860598365,
  458065086411148389446936716645898908944253633254554163413552197664231606875903952726162210986925289364022141292293823617097454726071236135041101944999673404494554578959087469235273253677919254880494029437718252496354859355769340114219357288386959291733630330393350070978320905619770888671197704131575730034941044473852880008118752352994570039429178987207414525060263691744177816019827215789482230093257381886775644,
  714393514659394799818098147883794512289643774041757361645540471479021160298539595507806499397917578429383916692017051869286022415268641211444272500964359508220299378820567743113516451252091241763311424104023013444215633146950093847690945712719578681160379300570136052901359513650031034962438392056102491289393736038203799452073577135298777196494653901679592195578774651459712478941548920315916339991222960830630160,
  720049876602098911508119377944024960529780332875512068041436906697957553626519265839286658023725860496076325351931790526450292990672222126666752430714849829948592007095048461318333273613680120524964355009909506279283197871178691196155241995052235239467754490559182995137101507154874157885830074123113547940582481650234181693351341782964096506314419097839904282298075074929296556558807709319441210186823025085775342,
  508100281626367657065666601377755429397620926146713523860208519178316665234921939029647282720079293856524759720764893772167291874758150783964338070002811311554384441981189526223930911274687832228972248998066487906031218421954812897715988111415543306455658609991915035732580059804356937588619176217813144464112036417202538335887798079975141678027143111673813619075025329690070702164062237271027865762315287759646735,
  666014031515210651663929867535526445983613759618767457105182510508610390684408843410224883067617058459929106853817422292969285205453281292424906567431323574417136605704967158612479959604546104924633852308916010951587409124988861449991228881615666467540749893362568062482235824653261642738304216904189033999799109514401888928732832806818366429217005026702804717199696541174562768806783715861271540195460620921230551,
  642444219926358472508914402116397501861830164936824448726160208276264468019196565024887214773980027603899899491805000956553650054497194284170892464671724062696108212143683580127895294409315397817330204552407518960964095233688534331733514428394449962677440217711593058889939201411132309194806973402525884782081385717796947618197131479047408629679949881296658900554582654196768295780520551173310468704122248887000967,
  548481617059207158807491271079716344751192000572799079725335650787056640116785459533566760487474512747456657132226839170221344514901436112243713725625809328330480733920160789453329395834789052572589660860041061466032346715549724567200421828213222451228281623326261186809411850282764222012638620176434389013782138468886535291815052617776901856329449701978079729750213848985356911205580721075592762970953058243624027,
  586694604296283948652791160768832990302151664676061121485104579107451846226215748678768070425402862136898105243183054626652191346884489618434208304076299043149824501260703171527887805484739663987784047027770827069767759066228161723532056062815644806471664194603713098295260661215059639044616713307578529715649513152289406065748921071751875315919305077027674971776653738505839266444888178308655740797916068790984081,
  899376408077849004683763579918020998349819433906328594176526592664288317589648987127612114076441415849776130918687295028560893294909771139599228998734287467540557630750596557066622953290584579305067850977171393669472957888090416211348459764416779474203427221156520459440443703134120514923566774152698813098209177311188896838468341470859498163579783685267397891412552409868862886205803780225220695589388096012953030,
  886493640310432963701535550888973675889882121939779120131386266452580612426332887022247168889258164379023683344752006651971440608063177447586285245123622485620864578674898573250419195926379302647816530179625072569409916297059931214503985737394160738158132872281124573679905372447923826410218759687327099085514874584706870019620806785356537963132838753314917116268419211105241904784125521005592849533028356718732247,
  893860148901861767467587504333836413259776792026531369789496302627512275193538838694267581530434040274283706858498297291701382754937194201953659872757496823426035844199193767332211184708599152753498797619347716648326599013015096143155761144854626243469188863289224577109745617320308922755594380008859433605563436488887852638668667170454136326948756180292084020530129164697458564388912905167432927878393863676914562,
  386705045278990022832609419338134799606325270557614360260695267882331216908838935931234622374371097395213282312186211151411271027923494607861615823929994971026427016252382440743095883514723106085081585806702066926603978485914482391631383962787415858281179897176852625082268609059974965869999144818370471190974813641872658293970754951308745977889627892847566452518933665616245366213065473843926896416417497275011579,
  1003559160638058532771993040271724172866046372983461981215751804199947892354811077977648861647522365778862050210452845412006391560652264167875264343718579584103240821826377722906242475218768524737105183371316139751806076440983946889210814326042752911632944025773411830048887743357437587816236565470577672346520243963746385904980645459476055337832606099968603323154879503848835212335607156065032329881414374583823933,
  663308578742327212511817207026175671826358181477678368606343261771390436738087540350110759001059980624752066029701948135803404829643973519624567994757431192028156312208139069367912644943182847548680405250460695544726082256517134737006547569538734437202216898032685321594630279740096320497265295732056926451718358704844896246672010584969592196443059249083404436177442381677087313175676284993034628219128491798226769,
  886834029615922427762363937907932354172969116198404274745666186183380824103897677601663513162043975244094822006347161229742674121719983114432756243623894028092275078939063911297033747612557202112277180417373130883690046667524751418435211587685160050307711602457239199766062661375618659115860918039847002522078741666321735353447745951601072862714647248034570240670594132749850164548694094442239236582500054306453507,
  924496462667933979112703534252373455785289277386852291325910409552926844823606660730123537732581692676854082310246869821431423448226835841177540195076700544992218125159132491658448715593798376724153782140536616038751664619995645513138671562746490356388542697536023043121561282830887905385895456394595651266374489582569361736233892370165346596530179412622133253713414171865471486867168692378351395049984390316339650,
  1021363134725245365394881779430441327931753638115616328214758510732717458444844293067880059192857633163595680681037455239485080276503014214877985096071832227115180731557392102563809757430116882370388545523459338612844215685437937749936148545064537140108784135803191168668522521123004369083844085561143599381011319739503007235621267982481549888618253149030087578650424625870036413871739911648717426464716089083622360,
  572639035860699190401933292031298533530968072890269434392135395668513174486999890198530128265850345448501922612342147876864948527029507764441372763963972476986546970521350245872794897761737921978934746759766882606952111434102028730497067567737814805171306179897857990423798093218219591576915679302488318899876446459671710372645512109360508290194137616112336390708065197485261886802114873432581004105102053094370078,
  705702000067772966359275951969918052714585070928799695547841640066528245886089308058588009105260560487018537995345828571045104862228412044695493138102909828064438730050603483147624994907365620126252446733542225932375166925736044772808138667229572229746364890242511867834474742658964137493548900915117506378750967691628941220053785413194481848742022038689684490472785819398410459802488500896940187951455138443381722,
  976878696580146757212663531319148167536878479343380687030768117192347001424210018525908661506471952240202789546600837275498540696275588929240733197118647551229832745682209005222216174977296831513972876737063810456539353181481643075559208449667075851135811337389013290418774725299139877511351666031699210905309918542010487692761983547351035056718706131582390765613011342545240856194017432354820449303126240152951835,
  802154240266661918154004038006285622148463151266262480283236255067690458335575038772809007877713275262138141406820092015153624046013994967037188775689135052602189228447615077180733908154616521265786456912712715017562447372972284162007730385246346874553217467435342367561116630563216513293092476812873087522415988491677238337272541826423403491943850023798181224832223935706426742953395908336709046821398629374690395,
  851371400076719246187691169487977080014587782567508168936953281952659676742798699425322452025388813223493854917137251055463831431577042806015737882554990266572659449670863203772627287365438316778644428567093841742826114775504984139048203144508768910427937502316557719549386152945129790770631796241074007094640220802406029755179308662373595180453045815575890864175013734308296019004038096829193627684057975491610067,
  973269046666695146599641232528786944044220148752781314366278152148916270171445973004709381961838844871055843714386436430089038785020617577858558883307607249743569556812479148703440767504452244852973085024750161588895500080907615215012732611169442536647823208738623778084910745877130932313975163532163815655150704478893411586639808764243414219031910460653443428926419340772715667313854251499017458622757713845178253,
  495877242707033240557702851878937107697073524872139640054323582560123024564018983228006012420437194622401185636964337269079255447080358514654526442078993745217198362673297853185280315367206957579456910511514732410904699521297070431234893500551768981507354717444651833681220105631226032810329491220289073197308892877879305270326730284957611753175430243222063315714553658091760648618672349786351491382083037330247497,
  1030254964970980369661339660848539864681009094243965488363654094777110794396158885740396403731382886042349280768672855603614725871419821269238501723994451584379874457422717483412844772015971758164993104771625313744286973296534754027945626249145379645813055132339886468018392440333990992561267231632093318642477957624510335314403423752726444570460839372957737565280618408093258648380832435540689158065138043151482524,
  1088104493031698396218958754981156680071958985235362477283618006220574619259017917483071641549347328562461128675104391564502205841193398277167890988555730001475639964414650918892061420928938286188286476183969177852796492481520491595433162102960661991651604241685550004561861160190846187910288668438831714041591799222205689990743137754551204998130407264910918514122335593128429963680378770603788959550379902844046783,
  917971348539558348195089031654115191650916814917038446408975817382138696228745899816126010371338595963362245653849850670814661482433524975007892245630209125889582232935443778118440719660605832135533173841156400145690921795746709031470850188688029628521915857161666669707489048585406521965859071610232764070149789394546088801616170492812717748690759898857076675050117516379828748287799965900140128744176739052744237,
  357944365545568682321422512840014815089659685479574676409203347138731696320244389217178345622586714740122294208153848422507755329666361750331402549416040491779599420877978525454208526112001555865790389037673459934663241420711518097870792810606735229963771778022100551474468561713261664021849726988242683216569397080809401964986369615037827821546953443170166393682984875579147601445881307958113373675518744306370179,
  742718215568371371625901737091838141553820728330968243639742703723776988991545106919631925694802547576544746459520382111579904826268825342808853865222172325781196250119162991729333770941248587165122887702878493130033563664998392997273783791984109358248133057194778902123272461468198575474274249649169516337385301928557484434631816043978653862380741879371404330353983665610133422324800406157961237588728542665275350,
  729436699355178370813316560028685989001346931761095382153136008615720837350027972191513395527481845566349603736900823878380718777727215946728807107399919627645065457792647137180927682700357676404878841036077717548808541484566270580267968257074384459522986929629009948391508503076416412196220575001698959775653665067580343098991800414979786519081067311377769236374068363113843690065791520481674604730869433237703921,
  1068226663036178255854182545558809816400248181078576580835642058002154883573480389078540811572960596680796648205053170105140577031673372029374751483449012820217118926739710710967201406357238861475129535963403709922823660431316816225211838973411725418831070906037942568964898770681488982776560528394587017209450262130962932791256603795699569619954293128390343922817702859557509305996716145476235019831338898523268562,
  1075342099786421409017736748901453574811680518476500674418386690992252230199425336512211036682497794821506862509882258546282512676269373954494852503711032972582822881261399386072875687091986411099349569526204874691020843763438385523076990829033185766913519814967569587257815676329819132166147889690935071879961483742383926464097821973101054004404469898731638160001653595229187788934613153611357823264394392428032836,
  581132973348793773232815331519577324772192229433959533482969624199321216488839674745150505309781749377608523268442420685497101625771240854346761340454773997341987096537522906619642642591638417570878884433766762278296953776248661575844935172715481526441051949807568154855134832251228928058759598503047188435423328737453068684286246630051098579094220650256155343895278948032596540483956753762378223676792617086224888,
  936102766330449486322578620310196359779622252993990963503683739101577698910908460397122302301348675439055416465536521054806027205546513971072156125632738218284221188258532727109144341786354713297894417840509083680482124605937702563971522781417790117466156921400728309629349016576393080945050624052994964911158935107132924646489193847858151368176498538815150407489159007814302217049532933064538761436767345387847495,
  1116030125152564250305921525304990690191490605932988633560011650709702433238540786710193843285985411365884187014744423519119065195740346916510470357007628750272063076338199462769411050841681573829661989198464796986047524844196699681783123622487921410069457246913282598564138014330488150751070361663410415889509724546570047426227108338980887861841398020775717283785511977203657759463402549613146264675890705371086546,
  776495721779266269839383540499190163696734064661900412412121398082919625956221344959798543270557303988992531421911341456995063228324130616597522020534030188132359992189353001736805630082660469146459455364263966294725712014614830197869545999896603168011739211779081876885444957457411663864910879927142182602477661767188684748995215284009379140031401080870499307114043174234244022774888175491426843351176371350246894,
  1105679962290384217689669826377750041987123380723343537472927768143526494624153059928053448724801625111241486570530760235022087197983237218179933908343537118486341405972440305096656965751015747428080117519642213072604050935666816233051493210888178285681149249088603107175438548703486567081001671571670806697416090616164549767149147305104284821924119164408270346654364689255426353016653545058441807372679319389871706,
  1062608834202808837138530553942805166619592395849016640631369550455065956315374945948773521672022960399332580886695820079938084674877027313499785454542192493603844850073195961694278680632388984394228805662380881424191895317486482577416257746714785387540823669951347070894492069198508171209531113787092230208835659343219030409542332776985156845850463850665301252131734129139523280471884422154205197910106932016622415,
  857274113898868613172205178279727231826016339398183959071282392544870416661630487704868210593002659906382753673883681449404744585300293321667655951472726526089778507355904660958003237475771296501949507915825439353904424601425263477721610108059149287561894332494558128321470178481626018742328294056474278409389258677872712677784585122444642898029946658382553533125409648178815899970319643270720829282302448990424842,
  806502883670231315070631941259118802651783318347448015591274631658128950926830017038476730630429565984593721736657448306628128614076935570249559588784356250516797697396422333545254104625886360441083477607535713411808759927904268888341572215713130094666736805164683382016308657357312679462313173539989275872397029779854031983691120112635826255982347277474938027875995165599359088690628479517947680969131041613210806,
  1101065225434272699714986502665348840726212058571928519955359237161461201186092936494097509887407547476109936951243596284249407278921174792379723690964976330541348333870350906966445739158844255667882565378675194905156899199612900069570946499740256962131587138961276491402446600904740172698817755725085300520438132300089340972055075757878698137766110825380753822133677014010473048658499403916903129732042637497422093,
  679859490576779150104849417817331146089670385431138947965483940645836590259301439303275786725973302556888223504103646915119855046974459173852856051062122461723248307696213658509103403117432054813380468796312994694163449316034312069435568582250549813072901648290295690270193320818060328734058802586212169533245826290366836036109203401017395143176292815565138784835422990125489226886831196681493581236028971424480542,
  883511822228643340701266643574537142971896539043301421940772619013073526637244018982624466686986745686719003060911790362132583070763906423254018893995224626573003694709400159144820492337912644132504577908795423708830463753093527917029001363328724331482736194674946298877223054505717054413699610161827708336638228241511534615073441718253383924911798196560205911216300340462610835989722229118842513480214077175859548,
  1046683652644452446900644963682537114118258828233924354946209644887346160205377176084221726326945872984434237404175057377408965924565155342627308955254033387953545368442724926881494755235598251321604980319347097938384896873380126408131379604426868413134868848001790366029258857503037087865304377592148685353184322335146511752459129338394695155395685125933000867250724985582523023597398883891289937568732354075063599,
  1069131657047860655863204081239305110613638223785088068554830472947991683110497346683344753053816444210414269623407657424183583223217137748576236503121355786862261442300834650030363286179197425055880757986002928214273388267634578031830887122954935507684533724625994466561613167129271008149818215016093515897090619321589047781611547042135904472665697192340796774937276969834920135992499777609347255892597758921101274,
  629008262767454704644817278894024860080231316964006276735388233838077095759274470054173649729399007929231361610588332156496267100025529842630294248060664758884870130028317776483481711436344150765577654379502961815789563798176008963231850129089421999671225018069069881395956897980708860375606585302778405407439302451307441475125892474089235836617151680134184259878342884262518537395785402763976716018041534262817805,
  552253283062452185578383291942203024076240350496302066916659302714330237935443462874789665837576751053871635924079586654098823644062737923291270411723767509374556449383315312372004149781963848565143921249681246171309921822539950537964571066102056914062762108715011243271711618273414558792608229939917528524829692625313099272901362551355994961589052451446173392368339943303190849880295231223907898303690465692714082,
  383378744723577975344442547580256081243562233388472052956245560944356654927393374121768732917363091127349982359965687754421427947672881845393479402177742862293761289898437535652575307845161660732784236156790098308445174622265888094162043337253652078641304510434163726920541244544415884]

private def model_packet0 : ClippedChartReplay 64 971 29 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP6201D2000N64 (by decide) (6201/4201:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1747117/100000000:ℚ),(1747117/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095481369/10000000000000:ℚ),(6371649/50000000:ℚ),(346261/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(7245207/100000000:ℚ),(1747117/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4862547735447/5000000000000:ℚ),(7182693/100000000:ℚ),(6371649/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(7245207/100000000:ℚ),(7245207/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(42867897/100000000:ℚ),(6749121/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(1747117/100000000:ℚ),(7245207/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4862547735447/5000000000000:ℚ),(6371649/50000000:ℚ),(7182693/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1748602933059/2000000000000:ℚ),(16192457/50000000:ℚ),(6749121/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(717056720339/1000000000000:ℚ),(333443/625000:ℚ),(5802517/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(6749121/100000000:ℚ),(42867897/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4109432758823/5000000000000:ℚ),(23741399/100000000:ℚ),(42867897/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3569223633823/5000000000000:ℚ),(15245853/50000000:ℚ),(40733677/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581998592839/1000000000000:ℚ),(50975649/100000000:ℚ),(36376989/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(42867897/100000000:ℚ),(202761/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(797569258699/1000000000000:ℚ),(42604323/100000000:ℚ),(5938077/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3313174358823/5000000000000:ℚ),(40733677/100000000:ℚ),(40733677/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(7245207/100000000:ℚ),(3132069/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3132069/12500000:ℚ),(3132069/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(956318226873/1250000000000:ℚ),(15245853/50000000:ℚ),(15245853/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6301761778503/10000000000000:ℚ),(835671/3125000:ℚ),(50975649/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6301761778503/10000000000000:ℚ),(50975649/100000000:ℚ),(835671/3125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5228670113533/10000000000000:ℚ),(9202501/20000000:ℚ),(9202501/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1748602933059/2000000000000:ℚ),(16192457/50000000:ℚ),(202761/12500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567203291/10000000000000:ℚ),(333443/625000:ℚ),(1386223/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8498456324333/10000000000000:ℚ),(4018631/12500000:ℚ),(5938077/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(697159857839/1000000000000:ℚ),(53059599/100000000:ℚ),(10218811/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3569223633823/5000000000000:ℚ),(40733677/100000000:ℚ),(15245853/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(581998592839/1000000000000:ℚ),(36376989/100000000:ℚ),(50975649/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]














































































































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP19883D6400N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231269620096, 10231269620099), (10464234352583, 10464234352586), (10698880655499, 10698880655502),
  (10935195296315, 10935195296318), (11173165340396, 11173165340399), (11412778140065, 11412778140068), (11654021324208, 11654021324211),
  (11896882788406, 11896882788409), (12141350685547, 12141350685550), (12387413416898, 12387413416901), (12635059623595, 12635059623598),
  (12884278178543, 12884278178546), (13135058178691, 13135058178694), (13387388937656, 13387388937659), (13641259978691, 13641259978694),
  (13896661027959, 13896661027962), (14153582008109, 14153582008112), (14412013032131, 14412013032134), (14671944397480, 14671944397483),
  (14933366580442, 14933366580445), (15196270230744, 15196270230747), (15460646166386, 15460646166389), (15726485368688, 15726485368691),
  (15993778977530, 15993778977533), (16262518286795, 16262518286798), (16532694739986, 16532694739989), (16804299926012, 16804299926015),
  (17077325575147, 17077325575150), (17351763555138, 17351763555141), (17627605867460, 17627605867463), (17904844643717, 17904844643720),
  (18183472142171, 18183472142174), (18463480744405, 18463480744408), (18744862952100, 18744862952103), (19027611383937, 19027611383940),
  (19311718772602, 19311718772605), (19597177961902, 19597177961905), (19883981903977, 19883981903980), (20172123656614, 20172123656617),
  (20461596380652, 20461596380655), (20752393337468, 20752393337471), (21044507886560, 21044507886563), (21337933483200, 21337933483203),
  (21632663676168, 21632663676171), (21928692105564, 21928692105567), (22226012500686, 22226012500689), (22524618677975, 22524618677978),
  (22824504539031, 22824504539034), (23125664068690, 23125664068693), (23428091333155, 23428091333158), (23731780478194, 23731780478197),
  (24036725727388, 24036725727391), (24342921380431, 24342921380434), (24650361811489, 24650361811492), (24959041467596, 24959041467599),
  (25268954867112, 25268954867115), (25580096598211, 25580096598214), (25892461317429, 25892461317432), (26206043748240, 26206043748243),
  (26520838679681, 26520838679684), (26836840965016, 26836840965019), (27154045520433, 27154045520436), (27472447323782, 27472447323785),
  (27792041413347, 27792041413350)
]

private def supportGrid310SharedP19883D6400N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP19883D6400N64[i.val]!⟩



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

private def supportWords_packet8 : Array ℕ := #[989242592896356288457046850157450827983944586635292711162987501906827389634379522910040605925232131985888944834108404904652848353675592842065638220970866974393248734505112615510943870322296009813505500549857211785485726939629297014443591381100242622581481285524991172196233024481367694171755124996422488620308577495366037201717614040059814844615950886669678111129532028156618237328258172124779547121678478307479287,
  1013328804234962692378872665302600653956043620466057311383813043602897859753993742997931874591711668123257572958285366482517888164958953660840762673264786462982000055585124261841636779627988624368628136416134356457970818301762899470657099766691083405495041475971866831827481041620171009573425654618082746421529392246867203589357006076829516323056170431631306465452398464359588774288181362424726379822827347466927316,
  998848954312291040000211822910789228333122895840673146697891801662918724219980074790894597658536852686530179058388611943283951536103833336531256977410025466805914817983024155557907164528959999208668606057964866514420187397145580978580930499447996255679894974282721229488836251083963123396602773190658512996771270554208965567604366140731117222604604993160725704656202496017270297486057675024459955360952896593135439,
  946179550230468274235559972732009705597746816450147038694423190228773991650226232805248874000684416778556436419396243166636498882877650121903447076354573571674634237986834057467254784751527024163684561113037418568133402231689278376806664552315132794724477318876746163728547158273237723536238543720114495674871927438719404183201799993909262258450523660053016171925971738664332674278407881036783925204788551867385019,
  1041509058580755807250531614209796353307581222676976607747183298941589545078249866697433438298318031450093033363542797539491117477665965171304070443400113244198641851335547076507462135950665861906930214715676380925684990807061734571041318506435301125103352195663409372547536764153027098915895835757726269531882341505498989930279822734567461657972956050783903268995255813603189277980656785984678767271979027374704170,
  744705001421357041049169090004792150436700411550420189817751555364912735497380755529288529908318325408467382289809590154625785621757821184780150252912492052545072258535154207267035914027181978747757709133391981783926491594234286121190739169416746824306029701615017468028925318749364830862442371511609282851566427889076597364916708513920935278373594986583667741167328580958139754109940707319647468217545871929386765,
  875179134878484611314581593896744049936255672283054711844746501561018786145794799010820278994287847441836091426132643748009224013821146033455951470800957209760969241926452764321346583390888917292865344166724833236682528769681654227156797978004826733535603578284808903088140503847294602525866588938206110746941609524947859704422668395398267969050451472992489890018296032910714188046188571196771965849945725659433364,
  959526946331707470821829017957723889444730265675853131616699135801179767089135034604127055292700055977683719709553570106028801649107941350816783820646593040808924809280926454550107406701470594113695029914521124232099271042924131959711919801595942859281465632069571475220277443287307761834458817949013459218443404565729502520594716213174351047124543492806815613352682800214230585309729216843517120648122810694190309,
  880580081845074622984260073642426078085903441843998043101152653079673100195508298825587178863918251551664072562928657435454224852880171769587031559454324280336904098947659364827404932366435949286857190579917045183278779759842238635388388590131570062473584552444478203446020417036710259296261644030580813495780578012725308007151926185149909410834324735149441678309759194420313680585885232750984975565277226216801732,
  1171813021624758642828059869703156764942049342067847644229207403439655801385975756932032303559746391786829382055887737062628328960722020207435842592798616777034449911555502677125173683834891987603338171619388496455549457629073265671130831357791009680626127533512835019921323500218055819975590957024514387259070134131510989553714050972244031377139374733560866053894813334439490116578168551691893510077256406476000412,
  700931340689808233815811879870966003412291426375690284134115240308288809565006651645980248456303318670362908277366475109503108128306747919975953376358710872933952031493475566322125164803817936119162847969760121960504795405420817412609901918616070848529672947013251280033706130711738875381529095848673928761279151302404933302431901776817364875445120410013640418654538282862900752187713693233721995037685724440120453,
  690709809085634301524760145472136077221715587614660876461447409082554410583685375512383496387986616803341921081337520513564397253969794939834357404588956646191743235211484162493443466716401194812280123893202904258285542759780680755384354908537303553550513917230744001289367787258082169443945825187504831591283950985781651304091434951317505955695333818061545970999161826516737687832452570613858260594305399486107479,
  777471658770054397131705690014301102097451116813244995012588316532385016962178075210785480730760323176170197917886808837726975526097051755823398026667709488261352650331295080348704995119851149520691120817837573173902764228301990219598964310442945152040211240188480421588266432611285003981278503799319963376231206661936950564717592557404356298221228575737639329108296195443674268870796494174126843359366726511949029,
  826030213489241744883222359434061703436102210316986611708474453990498130368134608442238644059328504934499569864089006260619219880436980709896295394905643430044436152389049215949206783774090012520826149878864912497389588797099931673665439455391566219912287906000239659591991834709195282807190730567690417052449045739090702693973909060597037876884871213594216665017180487149064432097924028071639343238746102214358494,
  856563244918708732108967573598052831133243574070147272131976745853779311977419299723990472293033729070137495167471352091306111986667955767442950364297084385147201524167938908691613242424463526284437888201618151724589842354218485659321325884533345445011462369688382946901644019643689299729698957973322520593731297348707373518565086209402343815574430840190386202001776397945784540041754794346471716501514164418821758,
  1100652555070258177758129869785976921776428203041178768565566617936745799448267247030377149482993413094733489283681925033696481691019140971012665509247422862433109341504841479460589490521723141626341583354763159644492516443071579561707234727187201606552221439834493036859786134304948555685716076979586160687764993133516495974618767590442934915957546259068092105757776564452993141269469597307236906537567494098060983,
  694108501306694955273053866093751213132685436317701366630080200539139292354277435390114549813625896781634015587885549641938582195268098295394831324403846509615179622294688610638142122339834644228888953215539132999746560337771293410770813503875651222054186485236917071538566681082983175419088951151347998641338149119611516040063634356501375054272549006477435081138236488942815334168714555208091265466937311225386658,
  1099755903907756598190030003865149605388683965028983541559116579548548022006228523482078309146392877543316641617271399322702479726228924431778462813249832296976299448837167052557765036132851404736414016631265347337457011856296801801919357707706274018341809511621130241989523369703538098599758029225013412632715769277785707129435007696402185119142181718195073560356350594890452664239557164952980632297073872753706428,
  582658634130506448469624899176390282884047966702857160706503854624342453214893079065786401634823984046374577373070934161854725222603623937114068565809155069899611814248825381842643908180650870237297580873549149971059660287839457929907042800564243598501787336304248716496683553309900951431766640909576528861219207542078145341035949976886912393393000150714550896967376766220289144565206556668136630834478976390359634,
  662063908087418881207261788140879939160518895119950714267476281158515084680915925156795009705494567365953500198981459328253991155051534737581190698498532166478781617638024714181955404317438409197047101975444630916143994072882884993369926197782623549071273919838340487297063830963070207195829057837231432720662884949197713554552726993910472007615757888348267292581029958605268869210089243178915094505685831043485249,
  553605745343929455244258763287674840701677746237238017077291228614368659658786698786455539513780828116788691353430031440765099841254615573990657560757278645077065460931067195188145212004290452911138913572111229033517910440476361511994682312286979133495647982147479620217949165701808322389360198707442678808452248341308836642340020524800825561891472421681087145314283286606700001183985129293357726318501010638786215,
  592968831910999358407946930640604026021715151151340491420976872742450310695277438187886959767446415582103119947040108556359781152726121594145401667694325099464614433541677122194400970522569390402379564362049285414378353547526629786772749770047614008369822028107961344272666204634815690220904414322982991876785536080103277819277504483601968441173659070403235553695533533081404681834228429271402369017394467384258842,
  899209052058818649412868870312157936073350078440036784082003258046894733486298140124859349878436477260101094438604466652616847518926473597176530480092245969248794004214131264920512308199513693981709752730807129773523826998301990246932877212680916606399618550226669797799791950069147565078042768022401018393463395336460999359301916891129828089803313752927063566112145733432572707014421091256867365382479266183045508,
  1006456563589333884826770811816251266904728547941619468449896128009967939431096449437201894767782998294326567543057422095464331928466464460185271982945197675592675927696434764001665161824382858462460065058385703835228357738356193114189400496297828991148312620790318082138386365224790452083282974599776827619257190777722684280595067305867504572460485691444028363383644868164751480213610280241663383033868911872626621,
  716567999930393339080773078575284056989846178064782195565116111581346269393341187289898279419190690876361829717638080860563445243634148986470453541458702131606223563059448354102428508670846389169599317423158585456580936241684338951153762210649777437019908408702010824498757665766663986098125301626002375720581564646701758721877560895491152351345410563458434229719739595966880075658912060017113391819652950738642780,
  1156172081229649528497754009124371678260208650419046320577882873389805025031996545395647274677790094652647799389596844704444310937955774951623644270887222854357324631593681546424920583962978778319181837913151905558926705561330820384567583314227157296972159527466650562099693200691565680540731781448268728034832453633799210239420615582897270314121269807511696516579740195097580088969003698138878598622577805704689189,
  877236378458999584489391788532611424160142129916963357559547399050511454594323672273333912977821014338645401607718152711836775774419823977615713165271286615035241766062552038761169873891946587704502171136505392013902860224704301239398741000468172006653680350621452290040413067476759752048575713332974968714390159389686665123120164066292641603465978642429253651298450920464792987442001172819279429416694431863969773,
  803356905132990523833978323277748783790276367213475106631551237513564470367432458142020310757265556197692830591073365483648432461147455609369826372815504755552257462840204310943885871716009794881313732536510484488236170476283168952927378317316147109434670846802184258766112846655823491875654068996176242226606980755975033642028316674871028734769880653689735567171254850885537060268409111766271578610618104828320396,
  1031758202384904743375320193734549233930883259284628377057995246984293635989832082668774397414140075519783894218550917003971437429204482264024260290656015506145844496877791815210388804700074412369938901433334159629482594951734192370627474257996705164546931148436439583735209907059639595647642520561478074925206864265853583629475999634892544363873665244075920782547040539012236487167056791400874770221631005629913647,
  560887481881537636750478800237651067919753510323855282018843758541847233668796049283450359528549015195739311185804919060412328147561513621661560635522017049065468454362445838973299774715788979548975818306731481557587987347111035212286459164617437704033772027337017973136744367581175720011478406244053703050201281817327814857611859967164027328973037490093898741367425898590438749944138624436718319677263579794041541,
  627268490875642316197784612265287479072494123520197629394144917277846201509652207195502244295589218889983242832090930276479753111691963134213509384827455465530344196447607416805408661448505457557114812028654588928622551325929744003340673349606773169198411489844431086490802128614843632671813179616659782561325658686424264407441840976541946070658454818050909089231724265207303457533459109829086246999069674480038185,
  1097546215260549861649127046574610052101886953372866235485203231721368741347623723454958922487892681872543201775748912183780010398146658389159130537260042008986163890136049657861745337586565497473211977286247033706889024939149535785957297495898722735960796225890903669344298172546605867381273438870228084479469254782126866371952269605253583878538330411048769529514724448525410419249598168014237057353844122974682880,
  1045597294348294860960680750644845160435026211742177942780623302765272477922148361297309642879877560700305663158193009208366370842497945141780740739912819025260734861234565693019228748584958164353456701845308733852189537198891772854116894769765939740082296909257671143907287933355699839472743932606405648225601362704116518092069498604075331584314889033594221130332403753160737405469166312908273923146506210068390843,
  686014798595952427314444920913312811215654937209283054967410594818903536640214890360837603840011780248821109510812290582257256140040294260984549920600489546237782778114766663876982361299112131002678424607493187624846263375016893133026084932798901399630804386992774806130698971744597202603151122977476863551494434897472736072453769290928956008369577413669042950534465406781245598594539453953120590986016711641716457,
  931530482805807005865229579646936492554646386806999435610051712118759965115459971111848817864411118210159862410796203255178785108845964617989343887722640600722093637856870416296256780532159519497247822109956171177252122206428529904206846494273024163583332400424706235348258209571440403228592346068067374336800174633471691790854020258546344246226994941441917739457067884819646506409365262322978162425375361493024876,
  483248304482323800536122778816427457857312990315552877711759495452795794521884049960202901012562878852023695554679437444309032169135563152455513435873528380795033856498475963352097621249606105606081324738174318020229080925839539326710435041452410327153038005141408823933270815265987625026725637819164014104745092099067581559143653867517695301380293260710530734750680463688521080219718192575797295912359344728753020,
  478443098807339081008314319396560172350004453354539740760396587781646126903716323486945913516587685355479274524575524293743009731862721039698342297193229176493987001196589080894082513919930822902641866834636267458278634410063076001806610564664647245283579290992615694997565413193086251584464738652469274104122632734469726453715852929632022105348647953448424693016137403889243614798874003780492254246577830175939122,
  469649315388549993133497831076673723740388983035498670968836159766274138659198935516336148349102031804661647831362896940011918458829157274972563123262781543354031456010448603174119397535479529939628178485916038690077095254280655846026884155995892833788011881060737100624827104732084645282507276299253466797986737377515487238061437726206459759460608078381002395773252908928786162373351702146910214672304709984351993,
  997428107378488890234726603355999315126409433382090310655787570383125816629445595389294783132385197869560798564837882635937256648672173751797308116835698828878858026194899525241159081875905156236852957880845314766201467454548135276635996364751366951334952808219138630335689261527274630188355407833604662278413132393473824945499929340157611319427996298978409731019671445475529073075288125094616202506575918490183448,
  1100002779087069824470759829853817902465158819903117932234528134008558224917864048076088045983599319928472640614039402055617581655588491276879820481790779604620777170829383465383320779991535579297281002563710502365005259741889137080837425935060045905276318392918649322360359163753189580117408052849068369619375738369523523539228435442139354031613546433977858381632540743592021790344493273496369391902112679147189198,
  1096528661358068612196619985965606603225058042352405793838143276679116873250204110525206471459248226877574725291806744153413375750067414789127586852972094107366658917819919876312150031876978800058692686476182182253009098527470469499565624505327749286160591190321838139462769402692968441548431597126277923908497996065803923026432541425329442467330171994453267053812540617189283002046877543902649173155838099264480048,
  822395590707997437291943571195457396976563186298579790221968343029773026527617661317680186498602617992666886650642441321104670625958778270097494026472629001480941044990791914687466299737498181995623614814856525737075162368299535611101056353628518460394464403298967609381989113188888953713080428509228284913976098581945304457262797327350937330355957053468152055163455997912563309443305256682817734767734431421096807,
  436228312038937747236153783977195674074610516679649371007655044498364112259644030783854969024283196135977685454558507410137005919453106184457779928200989843269118468921471489273922153926219052482813424781528385007508603409357952858433960808387004046428795025399175312934685533531296215573270872452737131287770952043583501369760959990663190069276357877115862466069106918706336316116795047102267461471413825954973322,
  1032796675135565639855550125718945549314143101580362339228597736627120669876185155549383445888713423312518543222843245834699266758203892695690141274218323622175744964837125767191202067624222495536226449119058533987477329294542836156431631947534530769635646907691354254826057237393798221710971219690185554224596011130246566868871991102629843855109749158903041922693629437873744595173743845867424654855823965593443463,
  387933931968634470358462850445226029861495740969969881642886242259232582475972707852962576581297385205250789978855499167145369808734437952465072771211204200736369877691368981742868488412927120748356333912560258109080952880525570411638882997837752990187978069004196569288161937494236899015083990061906693604466428213224086411471507078067610497557965678000336180291072658583690794187109012840569557882185339378550336,
  1043219346739595474178511835153258357822596756427566606346187312716916434868355773121936072368238980178988134642727421525127563049231311416790969487610848884101896388627106770074537735984149247637564365457021494446198592662749246056489999088485031133688929081722813098118769520802043471743587163542644374213640758903928480476179699711234086678805368651316810974117752612627993530769872083267927354501877420445902208,
  574311152476998465316471919911298128087914533625004266393712720603506607509151620920655656243958105315181422023779554894692889671539960415375788900180929537077199213709185540172450034955279973623326821750936370776116021838448211160441758359463912990474267642058146138088849619851278259791685500551769091348361237322329460504586641919206602160240532826986876588019346639375251822790558531285570296253204289451621850,
  1071008003503108149154382835665707756169480128057576694489853649585768043822783151977640363459845926016047526457799489762254749086059378082136511198825217296089668831165091853367917002773893530684055760568666635907736439285047652085828216933659098940824650492869122430732421777799098074185381852629419644993736254284907510133434532421446779966982900503237729052353926619283789584486473853794593911997695827001800036,
  566207682092375944225283091920420773714850943878809942229756501732558175215845151286287882550970512400642101261267441012742769988075561018734538602295890068582222877029449372032864829627577041771125625587701701534241551295783146926477749873788220034338666420806268033147345812949386486266070722081065144509732616698741126836898666410185898414876114567184022518276465875702070495681747879493989130177129809898665678,
  601024798988431485045814356960849786269763440793842304057882777890413293820797374263020742134170084176077845651949988108462329117303397227389625908236665604122586164489898878324548170180243026410466526955008299430273429565849189259855736047214988691281228817273555807119002611052425558889965625992441753782051265289632529906214469543370568050553854580739001913832811478049609155222956096328392758475052017858248129,
  601623582061172813080590959115149393745993496926936747687271582319834397826290558496750510592732702787759935182324738464591313756805072597240438465486028631779192670102927027680627100495655150884182586731985710342008860434353750829729482291463667508553207012473845161216238981713831253211757813785546771973767560801557639538690019238419830598168391962980583315561453273786463005797335274450435157046494699742593598,
  772640992403515017977376650898516280257445827789139999999789743828077035518740275292843432558178639041577761609826851653708117151995270773849399594330360115354523953203857823366089962242806368198585298465208822560876586695421188275470988787969726930258495981555349964148976397924412037964922361181952332725955379045720881058754796115831308435596079479574433152866904967405155025761636927232961301154290328960603962,
  593662376464948734390670699667792387378137921310696202327334986036658904326195469242282833584152768362785120280547097818385734583348845407840994870639469130139855319353304002453098688220135881788276564317296547403178797541752488170723151501407647866755112983342943835177367271120156060245887470033352734217819596100115714966472193181252350962366818650017176018388798805717046355500265129356216904453619956363107071,
  463621698484408471912786027330812246104061302130370581439502400186162808934549904034599757405148056617909487383244885165513422750276735816960160166149956749219208860006231727540303467487279977816401638061388660638049826641670837946846461989636777069533271593423259995504763087209943050035942738923153352943743345000157959969208050992269531930218177449857995624603909498562147031090883852824849252755100340050670642,
  433942594210380372749038897184886831813969624989707546725791210308420235412317075903196476495232370191381438152780271974129297851348815950949631629292294372753684249451437812149800811730669323413903321248957622925255464981246673419907097376685738967716059823681704171233250307490654052434432399287639966929340670474132186341459438695268960889491161783777120656466360930224879819837671020863710084433253776580381327,
  629157199840346397025998544967003544784332811533978669886347445006985780273011821408600486567147240827225334994684552280547031079799724679179998083589890951866010288238458404368749934517232778565238415375736869777010011367335125754885699870598098083245060918174319899057309998003899499386356101365205215530152673390309659661362670938785157736106143475442059300948454691422222552474036463317554216067650659770466698,
  729283633635944794171217501634151279917495203538656448335702567079150343413439685341866588606227743937189293696675215507254386705225270572157172703172295974812398002878441984149567947422566485125980135766444375734611964462569745554268250487545878245030860011995288676463451743837537557197590422453528787958053167032565325665884897881926109366091336453812297469460057624514787742076024136485423736021170889215704097,
  1068524868560948365974921769486270377155245554214707720243326954049933058528737427559122210424964380207557268995153605546743747043089934603853444658275353986679361954253122054129553052934007771254150025291772631569856079859660474970335230386080220178543532865882577887576894803952262180544492586479527948218556683571942629358600858191378866593413042222753667653127619616659779644508957590108306581270186408957328074,
  882492842962496477682694915772369206168025872052905274876007339196127548407517388647020388733019101691641300366523882191679250399534977289887701187402064323018879757297933727766488132679168317990249079593061068463583211561367043845295105046724431201976072427904469526453006970403708097800729961849266571297604723956719831177497855715702369637687861774020532629335246893258049070293040225200188697092695645118185451,
  613615658864379381700084889715106693070069049099679793901952491351312147112694836323737928713553330002451416872370064350263553129774750818288161057039098147493415631596434020704966775705902228422438621950178371352082134668210234145403735412268431743495955913969681076538397612948693796832393771237252101643821829654002276331066991005145028799790169181434398517050139000344206197672113573319311963875465940208796799,
  460386775672540112862903988702463506753481795182483777420353993280625301288180510057426694368466630248548103002560860713969960314841447718139290090477346742991222239697658398921269429436399960841071966400437850365818777041815805937113407688938295788269670367491559346683514619125444891644683610311859138970699666068110568688816306904150501987480476543988830071660240374315069211921754227948107204978326239403416997,
  891276187735288282059255226286830769031407188070062768310826253364288282638848150248857096625806591175200949379758694170363301274592476809034736800765910801555984638420405263154499368320756504581527821791131011377760185465622638996315747962401164321478132370831008661373195695430642731460376883756044799676316369470011597882813811783044689888533481734773658611476832030855539948533221506931955406655962817925760119,
  463996117502189300914417815380842610144456408311257696038599401369299140607978592191066066369793504358417659979672436749049354708458494485701202536148467602376019600318225551179572141595521263479015357517872975207934843924825594291388140299357825663050085877287064709327880783434753273729805840872584763142074591946548764015809991746470615658637499105180184954515921916206300097030371775404867819928228137599234455,
  58817875032036007404001701212314520024665490702274958690017358900003829532040413594308044702221369851125314165391887444033727999660615026944440951553359137860599551795280300708398185507340407568032198172691979002408614236577618354785722494308890668978194162609891979226625309180245156502775923133648199546403115902366378867890443543948385568464873008169366557100]

private def model_packet8 : ClippedChartReplay 64 1022 31 4 where
  core := ⟨⟨(7226999213/6407700000:ℚ),(25723389271/10679500000:ℚ),(877/1250:ℚ),(501040854989/2000000000000:ℚ),(109194111721/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP19883D6400N64 (by decide) (19883/13483:ℚ) supportWords_packet8[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(174563/10000000:ℚ),(174563/10000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4862600772213/5000000000000:ℚ),(398049/3125000:ℚ),(1729841/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7241599/100000000:ℚ),(174563/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2431300390613/2500000000000:ℚ),(448697/6250000:ℚ),(398049/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7241599/100000000:ℚ),(7241599/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4109477795223/5000000000000:ℚ),(42862487/100000000:ℚ),(421617/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(174563/10000000:ℚ),(7241599/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2431300390613/2500000000000:ℚ),(398049/3125000:ℚ),(448697/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4371587020223/5000000000000:ℚ),(16189059/50000000:ℚ),(421617/6250000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(71705186869/100000000000:ℚ),(6668357/12500000:ℚ),(2899833/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4109477795223/5000000000000:ℚ),(421617/6250000:ℚ),(42862487/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8218955595449/10000000000000:ℚ),(23737451/100000000:ℚ),(42862487/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138636745449/10000000000000:ℚ),(15242853/50000000:ℚ),(4072903/10000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5819959795449/10000000000000:ℚ),(25486177/50000000:ℚ),(36372597/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218955589609/10000000000000:ℚ),(42862487/100000000:ℚ),(1620737/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4727731784713/5000000000000:ℚ),(789279/6250000:ℚ),(789279/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3987934020223/5000000000000:ℚ),(42599103/100000000:ℚ),(11871007/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6626470545449/10000000000000:ℚ),(4072903/10000000:ℚ),(4072903/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(25052043/100000000:ℚ),(7241599/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7241599/100000000:ℚ),(25052043/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(25052043/100000000:ℚ),(25052043/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1792629670543/2500000000000:ℚ),(6668357/12500000:ℚ),(43283/3125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3485809894791/5000000000000:ℚ),(6631971/12500000:ℚ),(2553569/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3825401470223/5000000000000:ℚ),(15242853/50000000:ℚ),(15242853/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6301792945449/10000000000000:ℚ),(13367967/50000000:ℚ),(25486177/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6301792945449/10000000000000:ℚ),(25486177/50000000:ℚ),(13367967/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(261426276289/500000000000:ℚ),(2300463/5000000:ℚ),(2300463/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743174039609/10000000000000:ℚ),(16189059/50000000:ℚ),(1620737/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249350670223/5000000000000:ℚ),(32142437/100000000:ℚ),(11871007/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7138636745449/10000000000000:ℚ),(4072903/10000000:ℚ),(15242853/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5819959795449/10000000000000:ℚ),(36372597/100000000:ℚ),(25486177/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]






























































































































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP49807D16000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115312088065, 10115312088068), (10231048012982, 10231048012985), (10347206054313, 10347206054316),
  (10463784511708, 10463784511711), (10580781704519, 10580781704522), (10698195971425, 10698195971428), (10816025670070, 10816025670073),
  (10934269176702, 10934269176705), (11052924885829, 11052924885832), (11171991209885, 11171991209888), (11291466578895, 11291466578898),
  (11411349440160, 11411349440163), (11531638257942, 11531638257945), (11652331513159, 11652331513162), (11773427703092, 11773427703095),
  (11894925341089, 11894925341092), (12016822956290, 12016822956293), (12139119093345, 12139119093348), (12261812312147, 12261812312150),
  (12384901187574, 12384901187577), (12508384309225, 12508384309228), (12632260281177, 12632260281180), (12756527721735, 12756527721738),
  (12881185263199, 12881185263202), (13006231551626, 13006231551629), (13131665246607, 13131665246610), (13257485021039, 13257485021042),
  (13383689560913, 13383689560916), (13510277565101, 13510277565104), (13637247745145, 13637247745148), (13764598825057, 13764598825060),
  (13892329541118, 13892329541121), (14020438641688, 14020438641691), (14148924887011, 14148924887014), (14277787049035, 14277787049038),
  (14407023911226, 14407023911229), (14536634268391, 14536634268394), (14666616926506, 14666616926509), (14796970702543, 14796970702546),
  (14927694424306, 14927694424309), (15058786930267, 15058786930270), (15190247069405, 15190247069408), (15322073701052, 15322073701055),
  (15454265694736, 15454265694739), (15586821930036, 15586821930039), (15719741296431, 15719741296434), (15853022693158, 15853022693161),
  (15986665029070, 15986665029073), (16120667222499, 16120667222502), (16255028201118, 16255028201121), (16389746901812, 16389746901815),
  (16524822270543, 16524822270546), (16660253262228, 16660253262231), (16796038840610, 16796038840613), (16932177978134, 16932177978137),
  (17068669655831, 17068669655834), (17205512863198, 17205512863201), (17342706598082, 17342706598085), (17480249866564, 17480249866567),
  (17618141682854, 17618141682857), (17756381069174, 17756381069177), (17894967055658, 17894967055661), (18033898680239, 18033898680242),
  (18173174988554, 18173174988557), (18312795033835, 18312795033838), (18452757876815, 18452757876818), (18593062585625, 18593062585628),
  (18733708235705, 18733708235708), (18874693909701, 18874693909704), (19016018697382, 19016018697385), (19157681695539, 19157681695542),
  (19299682007904, 19299682007907), (19442018745059, 19442018745062), (19584691024348, 19584691024351), (19727697969794, 19727697969797),
  (19871038712019, 19871038712022), (20014712388155, 20014712388158), (20158718141770, 20158718141773), (20303055122786, 20303055122789),
  (20447722487402, 20447722487405), (20592719398018, 20592719398021), (20738045023160, 20738045023163), (20883698537404, 20883698537407),
  (21029679121306, 21029679121309), (21175985961332, 21175985961335), (21322618249783, 21322618249786), (21469575184729, 21469575184732),
  (21616855969944, 21616855969947), (21764459814831, 21764459814834), (21912385934367, 21912385934370), (22060633549028, 22060633549031),
  (22209201884733, 22209201884736), (22358090172779, 22358090172782), (22507297649776, 22507297649779), (22656823557594, 22656823557597),
  (22806667143296, 22806667143299), (22956827659082, 22956827659085), (23107304362234, 23107304362237), (23258096515054, 23258096515057),
  (23409203384813, 23409203384816), (23560624243693, 23560624243696), (23712358368732, 23712358368735), (23864405041773, 23864405041776),
  (24016763549410, 24016763549413), (24169433182939, 24169433182942), (24322413238300, 24322413238303), (24475703016034, 24475703016037),
  (24629301821232, 24629301821235), (24783208963483, 24783208963486), (24937423756827, 24937423756830), (25091945519713, 25091945519716),
  (25246773574943, 25246773574946), (25401907249635, 25401907249638), (25557345875172, 25557345875175), (25713088787160, 25713088787163),
  (25869135325383, 25869135325386), (26025484833760, 26025484833763), (26182136660303, 26182136660306), (26339090157074, 26339090157077),
  (26496344680144, 26496344680147), (26653899589552, 26653899589555), (26811754249263, 26811754249266), (26969908027132, 26969908027135),
  (27128360294862, 27128360294865), (27287110427966, 27287110427969), (27446157805729, 27446157805732), (27605501811171, 27605501811174),
  (27765141831009, 27765141831012)
]

private def supportGrid310SharedP49807D16000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP49807D16000N128[i.val]!⟩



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

private def supportWords_packet9 : Array ℕ := #[819770859468525392346704683765298813129727870954457689681711694450974132793229814891004994733125474664891420470973569587202258218351847168893516241568401481215448960533784801290614388133049987653520231650344932577263967071396019726099018159041944989615998559280343083087740188643223791883498035832499516082471153975538011842449013759651175488866800551656123694431733474012061215584985443475526434083743535001172588,
  1046025575096694573226093457984840069833794483613429242305940563776452692669053686048437974228942047859366389649382815676245281295481217075914126072301911759899454870976474542380257730763877749735504775152612150385374499459005539870538986100494749000729557896821669962221596526047719949579042448015745104486913279872724879366303262645679530140142557773917546662045599239489207413770466033954976682790348208364242010,
  773487534938013625528754586905186741016991545220042447879669569466531644696058928022472654162277885496575310480717349988814551413477728954787501763087398839776965260528843928727698441199145390063413638840500442641331988121258659349823675408812773193511380783800867992729989046085997413494688059503833012758309422531397557927140008531940602144660824951162417551183567445808298291866117498354707205988870407936292569,
  1056483935989149566273952938546482888366995314547806225936439651537505326123153079674049216017273103199190125075693308348572629733941521716194254120723389108231377185524438179602570827648648575460347501952652557673850337722290120706531109687720345068540667676864631484474078708764444695730381684984912891527158153592155029757400249671632994792031033961539248952842403919105496889917536962880100057264133347933994485,
  938435569734016193974866454266187558881820857475901373327036745656157151860776313269850578191068315924721331296010654535025012973349108809584206283593439150957217142748927485094172716831205994246685032564522538781749468293815294229991918264346761653477996066007204753555998209042871393265105316113550181841591462533092430421816715504492656141611267242780589253144279886998222373965743393466128239423191198211235197,
  1042282134076646885653696029511224406188839617293741288558884830249540492628275434136413520996332082257101925009077152145103161992506317549928651301541149905919983811898548985621916843326570305482443694368356683296376385660529018368086675199026440882484762325186133104921754103480782884007629382458443121181119525450116670579587084795620771274155133119448586855051172930807333006485459303313322122087489294090515318,
  772686590840775161228843129600929523355051780040512965715593588257610508380937417575074437524742889344571911205719310098539842691944339889528620364378305627409026959863960219218044467998496389299800092639227893755807758059104087427679825181099504901199729225510228082234340543271822120829261223460585558427138034418557149249688960585781623878434049599669451004955990609467374469259028994187697144667922354490456231,
  948906537768447594251381905384445608553929593820080280844154509140226130082739874021031137309016438972488693701252644209978537458804608890041777540081538104005873167802043409972009605021974949589772997353813620779245197223073303505106455762553600989392071142865338957265142739323049927937357919083931923092085753112967419884239450326596493035000589208582539322116855271332115995165378425646331904834916823672836124,
  525943311516702171458392306510056768818334196942490416484892718180629319114679909910045586846973769655012488868790518948414125858495775170434425511813069038467641818890440267564617089445213711594545130019268586339344383243998758622199624257470040749396784219634160107135405643250192923576319072704953085491826985719546471245133024560375673512143107800260042128637978623460299864506210510097878542113291359060232819,
  522112739568101808282807296276319726272607476705445620404001800099171529142020312001490853864803600512051869814557057600440310469133050811582749733429322895500807193326353464546473946576692258378000717135689806948027544297414037145347022258734926743855788810469564578786138688836099916688349223795258748053995523871764608235209268419162725319805410262598340407710334555605109825634563546267102502354932280051538323,
  353390341081332490051799211392597647896457771773781394541654956005810382569432098827002174772426904558026684580718251154857762901089465398946722608311302298224179898116357516705759546119664002844270895353252532642855098906868191802996682842572897630587782869363419459220867442585225891420777625190612841194344385301177731092164360331493204744229488239364074812952086085492025462065199013576020374100731468331699952,
  365834887117345120276047157224379477577923675525381467911309994080298748671238266613271373169406059932411165614737415795830177051403123527681927731620714424885622859496397320855850248487188836234939877462331698104241527239176384281198011761417815758877205405544970503596726574766278148359135310529700815444765239776138781658746898371605788787501524576911040064436663959674242788417037556495718360963072820573316211,
  847666498607979407253350816871835901547449851703435834395709963286940040902475188297977911433405548800508454356740808830398460262771217645361687991133846303229094888975684132378928925838293979090257246527460284016951510959252778688224499492053405775244272924915077544818270913033650019804145429382462568774806778405933084610227783060953566603660819134522340330997736395180241014515264157372368173282233597008298103,
  772266118115616921891083885402237810233989257744872701136929281555327841706393665098896412607223888873655431136152979578959523274977305937106851837516590129446993488109629742092371461435271306708694660756694135728373189729830927879256552323685963852060496183682790817034548646076132170117850213607549876706662707827792330609680542979653254409288387055229494418808746959409929516768593498358738978719014304712896440,
  706092350405125092002670339581663268910005981281675474425438689197718003104472729776497960302771839589258815061782613328379102684631898329529508293392102544326161060072675343281522756059681019898364519928433254187671208589417487658488661766702864981503273448256216617928854574910042895709143004191676471160708034420763148688076976950876118645951242342249257456362637090021802614695601914931096831936446289979904194,
  738399761386646706590893153386507139680806629781251561343722932042686676511579590276813941625440927543804506606022654370999779727674305291227154083440730177391655459327039547867991847994746232856703788197505042812589333941319413194068169472461066007269059339746963623447065364324164456377927254970378670573070172092999120842252532585119288467638158352885642719811677213208650369589142765742008891208665420479873107,
  714539349980967547525152994808629316782851630534821186079987107853148470291259007031970359625082889666922756139425388691947929955045036375504945093173314247434733018871916941111671874682881107366495261199004532122657551826828944686566073200695714837023094053192132082458366245638591196178887529576779851730584248996621802828997032208467748021226926527751689733336325519867379102010968071388885029121645184647936092,
  538598201212406664495661191461664175772283737775075642462541140016353982019696697627389097051580786624215720036625526073967153214956174053180938569926727007726916815578063189864134031971344961853207054872791135513865713414011369271437487762675824387172183344288231473044824486455948187599437473175943281057665887028817095389738742694258372544374346062818303579173454930321406424666808127748746549698402410920587420,
  584729394168648313520829922642761096168814262534609061051933053103664057708127340612258281906670853109544217465421596752434291576136862709520813876825208332903233216350026704135985941733047225558959961169324702936070736061916399755374809845618308283714099319098996884547795262768481632698490410699007147217578386122413943478863516108331708033804949668905043415784936944403512722247806600903912478154619519880991321,
  1181020986429908271205788795193993787183394179446648719048332469492723955592841545827958030608443050337701147306987015652962347486922824992812074252009746554108784126125700932766393828783641177038125394166228879872117832316437056091838347145514998767087837889556366449686834603868196484268326790286589535372686125322011852866296943830249330123014485345526912428547589283959703126376043364250498240663503266089085525,
  1171557324764356574508020289134137723102265223289068877429091263711168349418131187480305619905905010241897865372966102158531899160458340036911795295053410176041159037120122113434146900795538626301481524535780762004535280275047768368521127083784474466589432868121207928278253617472138461972863977235196946708542800106612576878363710803951868760480522053739846591159135825127926400810769348430049326117396250417296885,
  766791433787634069703674465695049660574140537159373967427945048492958372668403464548406741846167743015293677746077155530413295794553239997541918007969755366209733689190965059430124564759378535847207533878311498592384865713616951039920542474058856499218434617781622035924421577937554570603942877489338357098900165964656966882905646604800735241327416241907428808427259140712977954778162073490426021157736631969546996,
  1112940355332734545268804555630620150457289437258219663872448602952194812267919376049608560416208139348040459326059585303571106679271065166576970160146340316523166793649283257643980842228889844516327193090895625891669713834665892157093104029067636352292625939348839320442781402390593333146929270998758978510913190364261057483449139348566206777823430489283094101201938479881028237211727771519248112337736990463649651,
  769427321380901486015762515439348946878547516105303863482479581611124293667888147319819639557488454127175527674772763746268205023609208324506161994933897993827855185437250430649980044594430014887420064173385629789869062091277326533660405467360331720117695751989970915493802723810894387229617542350838650676105679664819054018758064063691309783400145552371242353644849510445761234185426645141998579213471360992877696,
  645433619237839381493104029938840313033634338294928268447227684152740367691975069799096304931149452895761652665231700477546788378395862766629611624869246461566577601904286894935620361707854290143623468419153999892805231821995221185239830088889587815552203457848538459837022251637226024433116948911801330162282105284398536217496617968513073529798756531135389847398553109295487977449140212020502415003608074255517753,
  430639960987320130246181278087620526150734082427368430598651493046802379166734215853238680966700875598212684442000436498437549157348703915522198947554948074894225362489785551410378355348551789957174811274704241176305449782956155644330304357439653192141241213162362903946529994179010290156321823307044703182841286857419365869379314427652872734574679351969184414027949253023065678732901530288515136424487126599268094,
  631526981899092568998244513228359331049626703777599083329684469894400330098270959375906079260739650804326761383253294010850504892994404371328482224472329187125443128070482619974659792429294898559912581097606369643973218247143611828879174035790562781852785013090331812993921439831816229601684949733544297003728673923256394331688496488270439455374445617750407201775118148350976825756025784798302841364521741701338158,
  851913715280497409091710571146419666759670836405237509877681782190921617159647581683762593466548307699694713269141366912613813082897530161347551209852366513501657241531558148174058761388717252783800014741166321771628636165416205569647769499781757818403102281279892671966999588536883824712452604328503806663471902388048952134477637047676073440164904799772722835733195582754294998046728997296080668102012766206283520,
  642140423295650383509493857219835365004878728820081426779301245908263425906051878291067425975492406446928644276944281497208110308316832438122382101053002666166688435702805632361492659274741712351943247365920984297102150711032858052738509353414273098227769399891836506113746898536694773497583961107073549464510580391453614372213746276886633995260697973278858137136404711752173269725055669733512601251920742568629311,
  561452775273036412099814311758484035664605913072268773260040863704202557923513443613952315522440803560912734668437073062159718070063302875194810045945396435486504548510396955096284821687852153607424217187257415597416442183772595527650345721345461889373026419530255415507775462277703421765787374795770194546866681087064146871758881135380770559633823640216494001969062502303146181723953240019690865650986870495247519,
  1051908114153726899368418387476510154860966440355690787685276998406458363120636186741426435307481830182123885096349607936192272501123688197755421213985053931599748369630210863969289948325123904025807100255418856819469762303913682660038126634938296530002287142930227293080847406841220999836569709901934837666528597416166130252072421561318407452162777179390593762327047651189110664507463089342851146899514080706431065,
  1107452289024737772496394645555526716621504138981886704457924830512996460318571894548952262943718703092991082046660341497845089943951971412584520018080588426160731755212864635060411305439123873932417213404041329442198454580913920806113303596524309299918668653470913693900001311916381676484420158866131448446166533096233397140608701299973672672834032014058333605021157336212834864766374625512187137581073758976454195,
  527423084723909168468813060927363652043466861851444779361944031543275548141368317542311239721433522922713869325600199574076548449425218108825134936452914388970614065907909619721430819311722058053711337375870017598169318537597028147802257729564192560748896914038282104279177301523818429841313594844883968891220447036641643516631299634564010506924094636352214882990167647295522272794383522858742694305479043921180801,
  951879821958373680752564338585812947357640977028808392204035431756123335108176699908449188770813277935393657941671372955251239905164576415683782163825250999991164599807392533777817579169374158730371600460297199547586188339347894679939141537455969844454079951621963491707239410669803521265738669687409124410478286031096437733819332143120221693133947234519960989318558409279645346173977807676568527520524096384902843,
  684610532035181142036581811313424734006151115798711831838663570641450671281394076058690914785287277651493087450644491241741700612840702002825628023919507501868443504380155953547921154376779721419233337235744853236745766023061893030799310095396434057617969886941193601343815203318216110995546584763717990308279203937335511116291875712418735040539566994616596233178967925876169815025665673157391388693276756889687263,
  847742926866768837752825681629065368050906572203980724895321556852840288938288925124209610087872799519134834366396752138939570235585263284915168575702385575104497650121976592140385895277707154287583568307616049328553055233931420064428952814655279750383963392182796562145728075137915954626154299687148589177247148610844411228367932465051526119985949873751627988469670145813838187756008870671875360528130642087408808,
  985025855144180281588174767269136928683581769390323804086298118337986610121462935549026246599213749085052353315245300644160870782272063637762003676605257750274360935107828057692576465726072783137774470151787209799143397963104888616595361601902924673545124566835683589164450538470561208651850468029327308855507629311693378921533737294809831276643991717655635410166045341932146739843221388058426911296652102287901465,
  500716374372593924701326024955471443675629391630302276243753339158296018467121694654656524263708303027843751654832502655042697128425623394639867662372971932775837519529501138971294720003152858203022900747918494179965568322377313820238572401430876519052735180338158401465067481997873994255769149183613468326244228378532632418608945972715409009879047023345382657818921144480723372809610708155349070742393703244905253,
  729312870777480378592576255197215731264266597719280462567445454994613268298217278907039593437209336978824372791474311931165010149360467444927126955233458263628355860584629936824754744474698119424902261512908364674661630729015545487706847406114324716523960251177412595804173890658232654811177505966335408385033306523663150810214451607595456853498162898041412437897028994446016471646515912967626984931791141076214332,
  356389423027954781294279529691711349664955043125033509530696936967633636944347908430412444318674974996181680995439086298477260373378611589200481977759371622865311753512524829770206375961969988236661815066004113522976618776253677511793938633650090846568409701505336980362645120884776511500802046413342946856713241257862727826534636722212087696915542229094618309373068802895921236161895349556223030271537430196420045,
  1038838404105722168472572620344439712415660591161545021377922009566140067809169707636688203363279897604858237542250602199945170064182051082070981277230505647227919524352352745337703332131995575085843953558985670041069942249791505949928943330955173566884675518170972524384873285674278442056427513546056228979984684127157291381645367302985497301083470693509417550514690230470809347235254064134468265068313667199393929,
  1060704735975736021712847328662839610960451946716814657210593756249988717216305269525602946352138802974402952782643159728671362717979340718330948325542131814871543269619372775873378721577967024894176351628880786718317934295010164370763318391525908837454630715685458716156923444554777127509853723510372305224954755259745711695678359343871368502205844032299819965482324128396667622372657188620194453332803448715191430,
  829684933169719953457020899922991858038816132337748460598839258042041835525682985558274208526860357390516551027974558195370371944530083765015314018183864117016334609762081682647153757428520500990166303338989198934653489476955718109572869970131468968734026855064754256694419266707649679767359327940989777453959759618697126923096345241266589503736069196081185786339597480525823049816295922033213676974419653329170493,
  374777220001392330023662788880853824293754320617544851189859509553482083420012632909192986015772662153368484836653574521315638408289549015364649902623304915116651237590138575480184256957924846587328897569787649552606499217160097589629572925345806683339942080508513325259996456000442357975012282549578592507969312249736269433861254480951265428520093282075940914570800892743021740681453435262735366773726411468368282,
  663720321610022430056981384240064242001260257273422024696595252762421296193755042544846732126072597686638931880091911921821665442684634505452763047785364167635108251523765081072371215189117751840272437418853888927640177640406267181059752182778479220132480434875152680092838343234397492942621389475096091211477241258320099779887870751980754126569545497864130784870410682288861816313653579130570686428595209177500494,
  548680545910946493295472924162751829052707856568091419007507922587273960704073814877617871230916219815812780704170009935013982166982866145416503133138015715465328990202085215144519303356372263953743627178072435220582640136401919768466718087413254016575500053907034565649993139033190364282045424236580298287042015469470248673967215299121168422488591850308396152922573901145986634463822778450612967636508944896643919,
  599304645164548957008763781545918292725430320843962629245998637037351082919339241543685990414415342316256856325042596768373408578224623420811936268177265393999170536055332886882531927299431433620044028586540001825983958949967316670978322171642843457908223046185487988038679931851777425149759504250709686700103412999995520134394264284102810357293958373931237951326706519268546241534888116419830621429952589370076366,
  927736785452304163878688346570202080496145125725019084036078712789622697228294484995591217921263746789343365206655505118373064721005861928230054709697111130594744429005989021492599920900236138054753305711828066014700599207413434761410083970362199133026323736648903964348012806547858940233647505593594771115735894882630719406640532225794398501548709571321550779545883871722702956570834121271907064086650272432241575,
  568722346709597356796315181185659741189274067032998436030970962338414183472999993016757051764722061315884621149635760444386801185800963826734947571996947412469518968000081164999135731367965949298585143126270632695217034686659330246158962082584305617409511060311555315576888679314234812695851097004439831332514757442217180996423119641939289530150777775865898111748689263921752976922038505586659874655330602973638414,
  1085947886274095426753064519117163319748146549068846910437647032163969263355135873745855546908704714504954551934027337613412135368331846003499443317171774822164252065342363172693031860344227814612256825832497694066739440795549933192905339335759701240097627735812814821412273624815682314447869940150345427016884745709988567150832242911440373885123218541283783167483683709682920508060331697209698516260559571174024827,
  773081696525658916479492195541010139312874839347060952414430785400255286769937234413093465092527217445372316455234447921564584418663631214261657520995986355947957419228261828642737025959443342292375053354038742942279896854755207084189916855747460438536249751177938015183331932798688640340599413080812024356330254079516202369289063526304542589108731431775278435652170796967066497629511286769804574397073745544994728,
  811841497747553037679589193485206921892064873867042606523990342738819030003932153488154201941314929377843196470014821558231361941926804812366745247955333004930672304502027394902066068044043852828759537619891656274045893837324804571491614388672296331903752215166663507144419241965542765256139720482175009604238078341935225136602433572487855529254287904325558168059071392437909613684970553286324890959616865356393815,
  663602017406592146922054698403254639895806832977139189201839803301237368286582296534589020745569359272257456129748003262862101997527899240687964042960336948199413825844286858921663456822497657197304183271027476811078802029715323933162230443901015009728820642845292922758643792216292103430311012216404480170966654465677504056839299314601354225233771024830651146069252109417665861460526025562086648851532180898429094,
  1073645113919386180265556155964104576267858538614139302072204872757565309778737561214430061269384757424226483740669483167910009832698972101344729255049494701993022894664914089868495941158066811598048204621282200580712247654912930062159090099405792239098612100798169279006573032282879411581513504119234144745359429658768730132987917511691444825943380398595039469257064573666270060515304977355860156147257510026978011,
  498360488761594420769854824346699653660576334149777396401959301506147260271706150194650051754793106831358575664780350231438663749507014434787200397450098430729720752415111210167160837495927718266694150445793497749584764972083787953770827994310345497768295286165391056853679906716342011058988460065465399744912655933603012613400186463986601394588329315699920496707215111208330566465223997656413692178077940054355046,
  1007463518505446865441716727366540633235062475013896973224723849028216267315422195664501984395024384347488690933791091200201065918007840335047592672685641915836201054388367148040842669865226735699493317850489543486123772928066991625791471799238048200745217913567571108498840420211724271652585608661335197135556190594871016404168034497162601561362413951046921957403335733118968055599558438371361502027973165800698265,
  710522044316973538453367671994913652445625791809427479130403166050791057651613840189166081684455778710300246418580736251111923487298025587211248972324416888324712120259175530383017716720263021858941381233569537624367745823272692314891895792078224215743475828487556996524628247922078210618897564229080469874630595706543887228092636131557527313647325567977501365244417407427531545349267618284309124705986692089332871,
  1043371509225076984172725410162820879679424911142961941352877397926974633813776251986241087627685683095575023440703955644395995158089179325595698676513891902084366853106267167743078667405549777391366726634465043615277225409272300514751219205275745813688118354007628661189830657366574844806224632932763212164392168808100405551755442032580050991443773707427934735714996331233879599335710847480772961900295907566511984,
  817453759307405644691581806353208983536830925123665555753068082112123218744838396308132073291506474141554214827370258120460109731375155672712705621634446488114347956826898144706857163560022063553396117936051522534918204571649678614771160124469679826009369810740809510761088153003140478537206631861991649816516620744947443378144865868393911532571953543808114160177061999140373354350408906750494852650660372797319640,
  347646307426603028635446781460620978301247364036258002476372429590406908516067772812237254889297830593391800952357659690297434281564911728981583746298568013240032949273006432071338384684364263062119144876298941655928215810575787936220203007551835424074748425587188295468016959612902334537026471276674896324670504857602281693747378842723095754513951755121680364942935539887280665228313512415816852620221600194182916,
  1071427757913080777116099968622041700415411595235277248641849596039171509814809803819983371592997307752537275669559392061919929656415654345492648445565723297427442343905319712483524003947919232363976557388549977669805677694855720665306450882016591021649117621413738295261174421141293057004525792638675456607684912955755015121158496546129982207060012624709001829580014648983118121928809344860564003992290769700878330,
  29793540008476043390126986524568888755184005926123503360666369622304617022626207118536557755930274458650362985954808992466453723425400097765667809449416517631581369380212468546084155783912086256875094305140954760458590192693909902953506066222748772036045885774088508428286086227405059455559967284586241747797581]

private def model_packet9 : ClippedChartReplay 128 988 29 4 where
  core := ⟨⟨(69649666837/61637300000:ℚ),(740528808237/308186500000:ℚ),(877/1250:ℚ),(2499609424201/10000000000000:ℚ),(69703817329/400000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP49807D16000N128 (by decide) (49807/33807:ℚ) supportWords_packet9[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000239/10000000000000:ℚ),(1727241/100000000:ℚ),(1727241/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2431629484073/2500000000000:ℚ),(3166631/25000000:ℚ),(213967/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000239/10000000000000:ℚ),(7196883/100000000:ℚ),(1727241/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2431629484073/2500000000000:ℚ),(7135277/100000000:ℚ),(3166631/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7196883/100000000:ℚ),(7196883/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2055019709073/2500000000000:ℚ),(21397653/50000000:ℚ),(6705607/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000239/10000000000000:ℚ),(1727241/100000000:ℚ),(7196883/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2431629484073/2500000000000:ℚ),(3166631/25000000:ℚ),(7135277/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2186289409073/2500000000000:ℚ),(3229373/10000000:ℚ),(6705607/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7169921231397/10000000000000:ℚ),(26648441/50000000:ℚ),(5764341/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2055019709073/2500000000000:ℚ),(6705607/100000000:ℚ),(21397653/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2055019709073/2500000000000:ℚ),(1480529/6250000:ℚ),(21397653/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7140998591159/10000000000000:ℚ),(15205599/50000000:ℚ),(1016783/2500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5819642491159/10000000000000:ℚ),(50931443/100000000:ℚ),(18159037/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2055019709073/2500000000000:ℚ),(21397653/50000000:ℚ),(160403/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1994513044337/2500000000000:ℚ),(21267131/50000000:ℚ),(737949/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6627992491159/10000000000000:ℚ),(1016783/2500000:ℚ),(1016783/2500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000024201/10000000000000:ℚ),(12498047/50000000:ℚ),(7196883/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000024201/10000000000000:ℚ),(7196883/100000000:ℚ),(12498047/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(478375291821/625000000000:ℚ),(15205599/50000000:ℚ),(15205599/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1260437499459/2000000000000:ℚ),(13333587/50000000:ℚ),(50931443/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1260437499459/2000000000000:ℚ),(50931443/100000000:ℚ),(13333587/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5226737823723/10000000000000:ℚ),(45968973/100000000:ℚ),(45968973/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2186289409073/2500000000000:ℚ),(3229373/10000000:ℚ),(160403/10000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7169921231397/10000000000000:ℚ),(26648441/50000000:ℚ),(1370629/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2125437206837/2500000000000:ℚ),(32060329/100000000:ℚ),(737949/6250000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6971887186467/10000000000000:ℚ),(10601639/20000000:ℚ),(2539513/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7140998591159/10000000000000:ℚ),(1016783/2500000:ℚ),(15205599/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5819642491159/10000000000000:ℚ),(18159037/50000000:ℚ),(50931443/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(134762461917/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(134762461917/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(511399733517/1250000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(511399733517/1250000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]














































































































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP99813D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230827711256, 10230827711259), (10463337330153, 10463337330156), (10697515349250, 10697515349253),
  (10933348570306, 10933348570309), (11170824092740, 11170824092743), (11409929302690, 11409929302693), (11650651862615, 11650651862618),
  (11892979701428, 11892979701431), (12136901005103, 12136901005106), (12382404207744, 12382404207747), (12629477983082, 12629477983085),
  (12878111236368, 12878111236371), (13128293096648, 13128293096651), (13380012909391, 13380012909394), (13633260229453, 13633260229456),
  (13888024814355, 13888024814358), (14144296617860, 14144296617863), (14402065783826, 14402065783829), (14661322640332, 14661322640335),
  (14922057694048, 14922057694051), (15184261624843, 15184261624846), (15447925280621, 15447925280624), (15713039672369, 15713039672372),
  (15979595969398, 15979595969401), (16247585494788, 16247585494791), (16516999721008, 16516999721011), (16787830265704, 16787830265707),
  (17060068887656, 17060068887659), (17333707482895, 17333707482898), (17608738080954, 17608738080957), (17885152841273, 17885152841276),
  (18162944049734, 18162944049737), (18442104115318, 18442104115321), (18722625566892, 18722625566895), (19004501050110, 19004501050113),
  (19287723324418, 19287723324421), (19572285260177, 19572285260180), (19858179835873, 19858179835876), (20145400135437, 20145400135440),
  (20433939345646, 20433939345649), (20723790753621, 20723790753624), (21014947744400, 21014947744403), (21307403798604, 21307403798607),
  (21601152490169, 21601152490172), (21896187484157, 21896187484160), (22192502534640, 22192502534643), (22490091482647, 22490091482650),
  (22788948254182, 22788948254185), (23089066858300, 23089066858303), (23390441385243, 23390441385246), (23693066004642, 23693066004645),
  (23996934963759, 23996934963762), (24302042585802, 24302042585805), (24608383268270, 24608383268273), (24915951481367, 24915951481370),
  (25224741766449, 25224741766452), (25534748734522, 25534748734525), (25845967064789, 25845967064792), (26158391503226, 26158391503229),
  (26472016861213, 26472016861216), (26786838014197, 26786838014200), (27102849900392, 27102849900395), (27420047519518, 27420047519521),
  (27738425931573, 27738425931576)
]

private def supportGrid310SharedP99813D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP99813D32000N64[i.val]!⟩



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

private def supportWords_packet10 : Array ℕ := #[814044538388853889258505217076171149863419908298509562408291170127576935109515959459580823135844086985196586000184895358086237249746801254303350034719071700854432176819100746421942878712949968733162632565344788334918577577488558451212923784749543030136644950583088213062471703977460067657910604567969623381164378741244134839438745017070305964739027296017546373182654533493329600564143378668669115083126125232115315,
  456226922441249838447878224493299476415558193899913649535360887911984426955896899917773700644337794538929608599628158726881602047925707489577046755102208499372496019910083216176394692762841406886811370162845906462632074223554352509028148772978209409893707763940445386630834569437985047285304897458334164699692959627388971048373757787707521602126145243093011838443640764532851859983350973054870547364637599866572324,
  408509908467200248518402837808546527388179763379681022877099432264025969816047523187665974075984322619104008274373397141822941680103519363515983974500211012200111084654506446078349383237137506673085635634863265588101031226139435258750986303939053663506528699045282027128610274253836137437094174444537471049454546244696292233096108962478078391788041433184543334297514231893186677856219186795958935754604204472506087,
  938373167471603984691464581410329733704398194854271334524697031804902488045851479011309351579110692963505313817411761333007835621072820715018321701370810515264261751621045717118822161759077811271930227965965637690742087322841418633166641555301504447508527804750016109849952238752449849473818412928919322019545443973081166743789292748101607099988756323024543599790301844673549389763515642483501952649596060608982329,
  482125636659244807500924837236834810142608851906953042995602150074207391541891016993719311287833578503206891013653454829659548019729856074563157451408404586338959444467811822492948910220588876112169122416853438130071593164274566972759142994699195030869348129160789467965141474365913725988255417146252879938107033580222281825623492968803856462873350487770949542223553633428991840430163533157032522029818258834089780,
  1036556697712922945083637952749545476458292750579499032543317645332949383481575418260435634819696849829000495345847671555086356041017001298317216639800457275184551736487137426167703361853092335789188507194338879492785653612524541390255280536904626974133727656387783050594050447267024812327089777073556014146261787546270136575387014226045569121376105820481391074072574367755611282396203489831547000666365467363559134,
  762778403652109668132623872021423915942192206623510049714747747588279897703428951717196462208768118834146352738021939296036293069058707323062474387085488751493271958537542367876345671253690543167508618099644027535268485667026970255998885228559336372756325880141067893006186358190909917073147469992465559162770773716485952220547886700400865737932264210157040298359519065247551081722091270478747915634191641986554767,
  714618086716607494611225390891550233310678511287702668300459426669006711934565797378735652607470611901326485666321052641556976424403002423338831855327024819992113904605487249308407974682007917611232657818674635381935620981983094713969528385580871673048847201649538861564968471397101919586182643307529462371485782479596287254725433292007877311717376734237752416890767322778960007579148345777795108661534281768589815,
  543618973215138205722816915852407921126638275974291648666639700653538814056097253555368040389530535529877861635234593661088239494542566554721000861431844746283989514752505159932809963904475814299006894689049002862348821049004774169421003718682620537098786830172217648178337030801755732311216042642306334441369600172507727153621753211714367896874750044428816053242643191124098534313369823920119038760062295183808655,
  898473853597891954335400138523958278154827893986873973600791282460799698031940605366214050479323411068415213324287704401623205348753391423152708206862680572092802201126991963240765451207163270000939680230339823761088813209990160629799624293901488261156676387058206852479873965981934827705588136054537449920917926090538777706940171534802774738130951832377950809473892764498948496096041230732727036418385925204359124,
  690313500248268739829768509059833640939464914018914551379497163409654428802673384923639314849827023525325184198224694514398730768455320919045573084763724932464845583168209648508496565499767683244161404217238791522113544475022482563137649244171279398040862724928819692597929924257382865784084153253501176227372273606494726426678818364149927793248420026397622901277322323132630410166229413385392089981421022646051561,
  345411195670289962754002760745675566665301904879888996335248652627139403838017168027237356978070066730467482155692479474058979922749573627256839385284646231660980512020142798615339943178919923074524113493842286740583264777732244742389888992917383400123589069883790367400453920793571125633961225492483940148125648181507119473449472368499732873093207720856081719685563164323055475448354095470736294707484506018972993,
  1027641581837119769127440844606157898231616305068386781303947586830217122117413212295766166012231666338165949818590156633315559449927758540435301041510585367005065330184346314890268572999883940717417212010898038679431214732602147320157786514215386959188608322972337035854502680799843750880842659811562589200014768706083608255354635322285445907227953007185735214216507181538520749531295408285764744389327416714921174,
  395248525324364208770559415602142430468934013734667816092771026345413185129492591285440098546773310072127455521904453923130968115882104250545790104932161251280319302398260503401445755049261959552806327313879732412029752454179153965762635893431382089815119924428710802585151389434529834201382807071106636128538717785424568619311471132381682319765420507345275233865865694619960671593350467742624190426401048790838013,
  756829396908823200191005937585010926516554397460240464509388138644427553699934044978918944840174435590549472567905946097702588109260001169574419323816057930289388989946507300565520418776497038162960858902340735856335719868022097621165756630675244224930720687198336454893016936705759053523395265968861333373296834157266756950203616075025233629431588188213248295255905009518279903377151445990004158193547893839910086,
  909699261128415813799397072020082619210423800980485023937754703051551675259910788559556724680183693511507677196846320451607757851886794265615064284875132911871862278417812725610778736719211482719697643164674274213314403210696480499886212771250110663443568345852059639749386520464989303583833997673226851655215252247264143813572154359258490420075105681198270825597807019605100351593622741037276992613034269088391663,
  514921561810573821818845654825829277613991463660295110106952892526551305207664538628012945960650368666371454978411738769575653439459175846274102755557022995696265076753439866968191506902900288469978884727983119972461337703573825061856704356423609369354005509118011015535767950545617986438086136865306441905592348502235925142192286545129579996664108426581282673558519502145676187281766337877301566235309347591071902,
  700411124807780319404750286159556883542989965959917474665380103949613395665344584346095181728296507080507032514672812178305703086838518926815914154228568157237814942271102806100886941628335385063650893237157489224533930347507955174391520827208000985795161992352982904146964410964702150559827703073106863909337967302602763527382529848094355704491843719590718739091206948012600155351668901510677785272694675596340607,
  1097330729843910203123781290356653081389292762683681672444313160616092040540951166374049469515978524563119050978546959307138746640757347189859503195899160030350085685207468071738170780192630274522309009936959335935726152734846251076613378000620614432159689547873522173737952449917958025638975301210301432314545532589323064482779346794534048351331574327371701292856271850273632996074395566434802275062624793675245967,
  1030967064469466958869635836169029181858645419234216848661126170811094896463574420941640645261602374079090819351646259763538206508989431973747288895619326510215207285986478841356133006564715014789263823010853095879830213888327678186624932432452667999842782981787502952254684578095151587162549812062805224731218389045427742137758995683740115041416048148572772395599252488442658111512681650783992897924617378891625319,
  1173169330323290010933669001796363679461497925205179237047786582178657876455986431804739092251503175999694124336706196531791955237935454153130426270929038736849665900197891964140025956641836026794925133234243024372451042367185575934983451245924955091440019404817702209496121825964192977951487367014131438573792020107988236568536890796981860331549315566098132879419450517090318082583648039783974129702855928331844424,
  749243384218060027757148343163104230604917578203358121593576606949915895996261715031292693587372217582362981976263895979897183277867927151193000889325918719827967115361858882527133587412862376521660286104495920557890775815077685159039646167556741987116225864907873601040127968899162139500167178844488444142210162672350091679142768748565877141293243059579174648513055081764772304823758205388579220602213355695514187,
  874795450860035802802825084033689157104679312061913391639138119326034535677576532636215993644830449501691371167515078709409032008305081170159055141131872719459944777948508944944086018597085576164842839502481129448891942384299726537109024057328180041477584282921234719828363545801116454292266573021104850804473341997458594798113790216783065639270394603590619247606801167608290232433971679590702834113706103047188965,
  904439179257264842296913466917147609785311261628495591385257835854677748321126240407968237740394143267099653768598326063195220661008100365902179967548023565749056311385784617410047947433618528951021905089661038757432181553325570721846068077767359448148981252956442555368425273840926343662384513817791455835420843191484657154221238515567197755645211736673081373578552322227259996394285022949351370865445079649308531,
  634751127694998425309154885087070296441387963647164946461942384014650520381972041975299743926468754779414497760276119490740966383762242478852959747646156577576096988258345598938907074422992146538465450204015922428210235641423708211802733185347881537969597806165958400479042684759574743701201147902362745875352517223390390109479478042264986911790105184902881960169697163851013975607805423424739466899917202459326448,
  970806930224501038278420998882775353656056286723353764242901793768922731522835829310761476620718462668310631210703182070212453489878261500707255926956803005410217383537402467181271858800721643780287701577422983763633227837739079651458794947456679893413173845195335500839021959055813011337579438424000010554996108154387391400105110566185805914281306615259899565641504278787336360720863041181708434499986460642056803,
  664074416833113404210551870308132873684841235956432082495129202665009809961084420699282937477227771510707766924424137321388817316192239191513675128646993301773547246804512136438201895429375709122177376253523407975884937100336954437076640419188210899468174100883866609761713305168384805523007710586197005969756157090388012575821095727937170848965994324962266624415232420361046466342212311149866070351573270672833800,
  831909010047755888867066050057209455744053682312788103408129227165080988935481758304281916448854848482259641249428988314884044180371660588887994459474848206182412634566196733866556090771743650931566471131681781219584161901135652194711230806008161242710640019978478188504631320630998343529452464200908977809076731702032100606594206610607569658961297338926144623953997743502027381058332564327162763821736121500781043,
  925529511138363446469302248963284635946008982119385725685339561698668522913200345513451156969688133422603373607778288101816705090691316350907719714020836906046147693413059557937160874702980080703192614593632376238530696491780235022014219886643975317936984316225598503286198285514717183604750338053013130671970779618972701052797696745832811342143851098436392171704185192677496864579870108665171047581668044113576470,
  1116323558049547135749350606144172360497429247047217285992323020179871463546885579951933413131814392861717128680844542530463047912069715033084337906920871268607865198078053525669785964528360234837560323736599728429224556337758503035398932454967850311673280146244716765370347461071261190657116258474570745047801303969796531650472568884666712407378164186427668436266093196825065546275586724756596356998232034092390311,
  638509258814954484520837296781023406093023815414081467137676482458353556153209308847861780845704455082611119870047843966337027450457080461484363916217215363362598647552121193121882813017119387297266876572839709557645176218792275957209424375063853358461012895359079039586409894321864430329675612481705368051146797342703106187332655876928762054994732937289232686578539559747333478444948625785685062310256496639519145,
  626118299167511551784727131428281401800736339171816189573545905936066691467709716517243670832049743363913165536213292226455140994484482067068159694486733663695010711331502961018908585284080038257136593867313607570114245779143322459435843895299875129798732913871162465991840211601856231560270691313248935791648408915733886594585482636185447362990966153692286033244372506525260921561215388591302881634986039980675677,
  695752072209056116773115213261779659998618502356108169168246751997484277197677973560011881474972245862111148131398940300636536618055772947907799369366021381695938695127876018806470515966266424652246135209890077794333389316504523743422040218006962521234269842730447977080417228921206135797399526591797929281563350149614674393828035361108885494074324390710821052927867009674206291401153506734375194171066476145768914,
  1114128343054419662513094559296286372792805998358349310029171020010035876430648549300343586960684484369525793316374228888974053649688442345224342142239778925656548134667188478176120992541888412785187238816030851848668517108356982752691000958182281312850599847770449574976804149713100992331538235668009248580216036483010594997763851273811345281661921739664529281663972524389404252675830790917594492183908071758764086,
  724778070518346200100661809271152352731959994508800069767496434098768869103185842301907691550746160235554221613721816844071361162857689364511488426755046470566387358169913682876070660859478875864689208382487736076517041998724678923471364956475651902165231342325488567045678372728212029219720329801818105596906934511730668309774940746053287434511395406206438958564184316653237860851931704251440641459232912082577101,
  510212032635243267472226775711954747870223917216283901687154311298016920027248206421458268515268997369849043327789216748122281867118320136109862695596114315913709874742194518084985043991872438739301702277845304403928147186908810527560852470594338480477994195444028190841877269891904423069017161843450987108592221352720866967761109091518000303304753141759089134632231546372670045030570336874787054344496916407033121,
  1077930834166753007796162870150801074488745492896790113605025671055095064112376700953860352293603314455421897624841659594905646890981278071667545864144223384545029573483477067962574888521876173384835328406199451398952930428953127943445025070793088066453037736363099272256413293277194813387983110000974750961153093155347269913243702158328815522666973414515710246687130857784938725384094193589216304715694501489729977,
  456803060065881575819933881894750196175299383635076460396984971137159508914045272604875065201582678659205147608180028260740167882459859034130050901476008149378984561882593453891363904635344033166907352220988707081061626582059340155634068306868283291643442022143777093387937238611518524776696588802784525722327576499293387747104669300857412790062259632079917220636283128410394317437335471351994482014048677893377557,
  840782509039629068086370531864545370495296934868680910163052548822197054216211006172821212101228217695484138553691494636686661157417935512471009395843142827717425213470243619419024059506585530475129781299626631865579353709383934803415394963431701828949267886293913735777162530254991201539413389360773818969464704877476372773574078443818763898620852896261348452491435139775501232781924106267182005563251247016809135,
  1081399274472738457225905206449440864444902819191864846138095288876203195276773582241284670905047227015256612772746404873022617175485134727943310247483758643136463368016133014122019507338016361110105883870131619240009126917195976402858693892559567007212091150282474697119381320051800248588058050801052342395331267865688431646110954026562154136551065566641915365036348724182315704364119289107006840040487378780115722,
  353889927078040449474228805335006307752586795025566952866911476698042101924958476077549797769378588891836526156913301909387950092448078686493969609844204655130216710462366623793610616140405413959101050798281048309336557644840017575473618462253769312484439038675654541410066138674105722343468499342371251158216827599886220935971664394241451790954890369341202098168000835374318417467764014507056889149503171410704591,
  1044500381777517379776445283523066708223495005836442582365017154270181794857782258279778241112262556921179376146818262234725288260255627247940960297440214010781893149096426368819194947286621384844822860739568970787562678805720166409290012203175610500440251053384336622328329893045172950562277356219808724380378357026838177707097484798870183592861898854878242319842785169978306344620071817998073036728151072170123917,
  679014950176119528112319141786345759606870982818166105769337236399630467572223781210909535480070540073716659756542894282271628078830556994917405220845907005951846534733236488558074530323648809049486044494768622217839018445996074644998250864731665022726489711173073928249582715220818979973435809479039016464885811211008189768141782945245215623452122608640087283749729908252128858846189398567094999807626179270770781,
  899918595356721089167087188214776762713879121835358404715555894538235037524037246252674843052781774512906596412575139678201405396727460275208319563764422082763375784538697178380713328899879025715142582417106328369209420099674721610716675292876334220678659361233932984985948127010839863569957471277334704874294888481875399932254136475247075141610606831591870670444104518787274816332812124705584443616763367649421835,
  820382636163777086527166390374288466129199626843747643092427599378647810050109268394215350337661140258883674161616483334333253427868435373891313426536902356318926800555701465974675788581060176781074292466288234042578939670156782018532642550721334790676038758016502942740857398945128739762845537413648179825889212585841661274277561970603482788077460131284474567376210527154749677930528097554333895275072516038029560,
  1091538172120531081225279814363664877718622096150483008275633688490741724884504372482897603531752878392445980636903784518672316026477428441408356165147791884875113189285173739566729712187222981481959238322275079596741857092685193821232823293406186734187158297260672252906740266559971575410017974118653711630513449976213307419159468132934073313933750278998222951234335602775191629192014709906648431842604199757782680,
  1099031143535188886933581852340570432974691320751190545835252097052028046734865529976583659941709900385840255341669326855828640053807701211714394212432532717576783748306279343437029609536900836856704819859264520301271209760486447041751160255556881609861852255341626592612525828528077676751976876428809362139378616255118982425543540000041464976621408126753708777880131578441675350877381079152229938629718590416762899,
  1113708183679592485783086902211126060617664991584491694628682951050542306120293264205415326885524950832525066669030898092365165340197268653454248900161865816397174725147528150404804319685859471729502904794290115847275056241550045382452115752303309605030921747293639916618090332751058464587149584124867169112505794203759346182518486497283255019028667493853442377469943212029625449845968803319422161786795069751123854,
  1041419022347951139468750888800265869425361451580313089222218095650308767173335467125304053778994488563203598827943172694599066015613328670110058365706682109435728268038174349395356492459929528127078674114471306475470985862809217937584951583189698349842457483049268202385345818925830554035960386239661652340220121712105621863716757278309521803431662603336036757664491923491009146619966174699379191655116759864531038,
  873687699896447256295318936654148803584683334646323235361003824433766456764945568715500251270186791191034954670357211657293908886000223674615721055098058862813510835003715985066860216866255027449423132787707062913989657008745366698435289723041095360804519631179083130151933293312754483997893740832998095890880313696405322721218282572403295467454273904130098576833209100495317272927742449426036128198085981572245063,
  865562240928135529862844346430413758580915065826050113456752914749807357375997043825681615487416237379527725813878693910118148235014417214867993558690214640254494478414545664822832194069582407349698614453471935417901096459600608520512317414482916733460280746720509429969838332770393496517947331839941252751138202988898908357258729057349160271406415049186066688700089333674712257370786458919879719819189114631195203,
  470458639126002903268976162236861576638480698618146281631333686834480347075163076082462662735664813951186218623692734624512370678398092599349589207739264788056650294619707459391638940449107488834710140153947208164318690866384524217984049791008037330931768679935281137605652938300237175247957608175520457181198860612003536957535076027402969071953596148928075994472664150933479538436510115774006916348610306227074961,
  435450217414693881581751149170096499443187292175361211391582728826134146695564985593867445525797854777384747118134975401387743001389434728465882745009488832660856025329722042021072345986838510657100831762879090796263287519593326503942731944715476025407041612022387328528383213741393791418405644022234724259498280694709633657655767250687223301435323152324787912307076864813830105583334063714049119267104290308147569,
  774960715873948662621861909337485921695958857416054025621039680136565941520942308785779640338079159556412748072654692226023121143337340684044221539505879400497963678785813496752105468259822142638958560070182522947442858949995305113981531219944839683490220346382842361990809648886253477484001479271542613100064706323582334018750856461494085540656377994634359839705726760148418365239355199946171498919554240764388482,
  982521725599395286750701772850138970466331774442821401728300733937426753048293773215734391725758574581108002174196177322642912706754468894582226466670894289340060072327648409045456566340059107345941937545161003635652232770898291607959960474831185181512992229312133811894788743767650112998307700927245226495926204187693734295723051928390063881236009801591001379744383675961224668765620400497263774891806158977238561,
  869022399940684555119077581084469713468348523459872914339586370071588534841022699664283632022619821517999445914015115151501999155666723030367361071363173607994101692300840554854323917727735370152222920866553878233559154107790953748051196401567011093738972804813499126309752928588480802839224955486135374521964504495639521206150890588040669414931554290618452941614428217909582007850184044515050684372133095446060382,
  437172184003565326727216153928551045515553040998493590350411268184942705302118868779319671907965166967516858244040174009441835964440429776273200938918872943754343673811951720750087859648639475615347221731583816900185660746666711645172270645673724422345582553899931178338139020617953944551673858815243941828437318109763728688776050186097212544479033132895604828940114607765162311580496372057539777603803761291849441,
  710891720538762850727095099726913618633788502908557678960734119053969091306043641976284257546241366964411969421314521959502631462598000270697789366393166950180591261935624910725826458557709295951412513001310012972282324774838853196565615407622166869408533479499442633494906397315843188946331034482360921269031812453533072329462231705887453085985714412975887715270808560372180755117379913171215931125852331999060049,
  1097502318477759673391230160460306288410219536134173648693877626184364211390603176506098557859459492901680658477060275506842545795075707380365574377727750945253820334188569685309943217884643556451674792721981202196798302104477007411016309028052379276496911323090189956740793564282611481916085204403126255791512017332869184680969433462133085146579850064827895272149093973160780159270814821283888260719165945963312836,
  338525141958235960807322382233785303091702326273569981214081730298937877095088787594186472630293028260851276628182758360067409184068790942538084871230542158756090150775573044733314575278663528029397598736952064809762927998292883447861963029630076480790642397544313573079900791937384170307463164539213091081426562215876439810491497418722338756424117658229766602591599190753732210635846068841373446471568105878375467,
  13838592012427956798467714580384682765738972958874838037861063728808973935757962446713949855211001422220131609024336167851210792187696675441328368542359584469662574069872567207286348427136601516900945551367276733068783220708248247995098354890129853081015621632508428637351355669017538807625501557580947337255073539330526319605239171981948257105049046233645075474536009009992915391792300169]

private def model_packet10 : ClippedChartReplay 64 975 29 4 where
  core := ⟨⟨(174800353073/154401700000:ℚ),(1850560013673/772008500000:ℚ),(877/1250:ℚ),(498807883083/2000000000000:ℚ),(108631733341/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP99813D32000N64 (by decide) (99813/67813:ℚ) supportWords_packet10[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1709053/100000000:ℚ),(1709053/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9727829114161/10000000000000:ℚ),(787243/6250000:ℚ),(846913/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000279/400000000000:ℚ),(715247/10000000:ℚ),(1709053/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9727829114161/10000000000000:ℚ),(3545847/50000000:ℚ),(787243/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000279/400000000000:ℚ),(715247/10000000:ℚ),(715247/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1644241523083/2000000000000:ℚ),(21364159/50000000:ℚ),(3332803/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000279/400000000000:ℚ),(1709053/100000000:ℚ),(715247/10000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9727829114161/10000000000000:ℚ),(787243/6250000:ℚ),(3545847/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4373571981357/5000000000000:ℚ),(32209591/100000000:ℚ),(3332803/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1792333731937/2500000000000:ℚ),(10649409/20000000:ℚ),(5729259/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1644241523083/2000000000000:ℚ),(3332803/50000000:ℚ),(21364159/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(164424153047/200000000000:ℚ),(2954961/12500000:ℚ),(21364159/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1785842590059/2500000000000:ℚ),(15168449/50000000:ℚ),(40613771/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5819340956049/10000000000000:ℚ),(12722661/25000000:ℚ),(1813187/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1644241523083/2000000000000:ℚ),(21364159/50000000:ℚ),(127/8000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(997529807653/1250000000000:ℚ),(8493919/20000000:ℚ),(366991/3125000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1657381677559/2500000000000:ℚ),(40613771/100000000:ℚ),(40613771/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003083/2000000000000:ℚ),(12470197/50000000:ℚ),(715247/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2000000003083/2000000000000:ℚ),(715247/10000000:ℚ),(12470197/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1914303502559/2500000000000:ℚ),(15168449/50000000:ℚ),(15168449/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6302595663797/10000000000000:ℚ),(13299323/50000000:ℚ),(12722661/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6302595663797/10000000000000:ℚ),(12722661/25000000:ℚ),(13299323/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5224967313797/10000000000000:ℚ),(22964417/50000000:ℚ),(22964417/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4373571981357/5000000000000:ℚ),(32209591/100000000:ℚ),(127/8000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1433866983083/2000000000000:ℚ),(10649409/20000000:ℚ),(1356359/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1063099463903/1250000000000:ℚ),(639569/2000000:ℚ),(366991/3125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972162840107/10000000000000:ℚ),(52960739/100000000:ℚ),(126277/1250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1785842590059/2500000000000:ℚ),(40613771/100000000:ℚ),(15168449/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5819340956049/10000000000000:ℚ),(1813187/5000000:ℚ),(12722661/25000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(133605665843/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(133605665843/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]










































































































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25003D8000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115094073983, 10115094073986), (10230608703418, 10230608703421), (10346542172227, 10346542172230),
  (10462892784408, 10462892784411), (10579658863645, 10579658863648), (10696838752936, 10696838752939), (10814430814224, 10814430814227),
  (10932433428045, 10932433428048), (11050844993180, 11050844993183), (11169663926317, 11169663926320), (11288888661722, 11288888661725),
  (11408517650921, 11408517650924), (11528549362386, 11528549362389), (11648982281229, 11648982281232), (11769814908906, 11769814908909),
  (11891045762930, 11891045762933), (12012673376586, 12012673376589), (12134696298654, 12134696298657), (12257113093144, 12257113093147),
  (12379922339029, 12379922339032), (12503122629995, 12503122629998), (12626712574183, 12626712574186), (12750690793952, 12750690793955),
  (12875055925634, 12875055925637), (12999806619309, 12999806619312), (13124941538568, 13124941538571), (13250459360300, 13250459360303),
  (13376358774467, 13376358774470), (13502638483895, 13502638483898), (13629297204069, 13629297204072), (13756333662924, 13756333662927),
  (13883746600653, 13883746600656), (14011534769508, 14011534769511), (14139696933612, 14139696933615), (14268231868775, 14268231868778),
  (14397138362309, 14397138362312), (14526415212854, 14526415212857), (14656061230202, 14656061230205), (14786075235126, 14786075235129),
  (14916456059215, 14916456059218), (15047202544712, 15047202544715), (15178313544351, 15178313544354), (15309787921202, 15309787921205),
  (15441624548521, 15441624548524), (15573822309596, 15573822309599), (15706380097599, 15706380097602), (15839296815450, 15839296815453),
  (15972571375664, 15972571375667), (16106202700226, 16106202700229), (16240189720443, 16240189720446), (16374531376822, 16374531376825),
  (16509226618932, 16509226618935), (16644274405280, 16644274405283), (16779673703187, 16779673703190), (16915423488662, 16915423488665),
  (17051522746285, 17051522746288), (17187970469087, 17187970469090), (17324765658435, 17324765658438), (17461907323917, 17461907323920),
  (17599394483235, 17599394483238), (17737226162089, 17737226162092), (17875401394077, 17875401394080), (18013919220584, 18013919220587),
  (18152778690682, 18152778690685), (18291978861028, 18291978861031), (18431518795762, 18431518795765), (18571397566414, 18571397566417),
  (18711614251804, 18711614251807), (18852167937949, 18852167937952), (18993057717972, 18993057717975), (19134282692008, 19134282692011),
  (19275841967117, 19275841967120), (19417734657198, 19417734657201), (19559959882898, 19559959882901), (19702516771531, 19702516771534),
  (19845404456995, 19845404456998), (19988622079687, 19988622079690), (20132168786426, 20132168786429), (20276043730375, 20276043730378),
  (20420246070958, 20420246070961), (20564774973789, 20564774973792), (20709629610595, 20709629610598), (20854809159142, 20854809159145),
  (21000312803162, 21000312803165), (21146139732285, 21146139732288), (21292289141965, 21292289141968), (21438760233413, 21438760233416),
  (21585552213528, 21585552213531), (21732664294832, 21732664294835), (21880095695404, 21880095695407), (22027845638814, 22027845638817),
  (22175913354060, 22175913354063), (22324298075508, 22324298075511), (22472999042827, 22472999042830), (22622015500929, 22622015500932),
  (22771346699914, 22771346699917), (22920991895003, 22920991895006), (23070950346490, 23070950346493), (23221221319677, 23221221319680),
  (23371804084823, 23371804084826), (23522697917086, 23522697917089), (23673902096473, 23673902096476), (23825415907781, 23825415907784),
  (23977238640548, 23977238640551), (24129369589003, 24129369589006), (24281808052009, 24281808052012), (24434553333019, 24434553333022),
  (24587604740024, 24587604740027), (24740961585503, 24740961585506), (24894623186377, 24894623186380), (25048588863962, 25048588863965),
  (25202857943920, 25202857943923), (25357429756217, 25357429756220), (25512303635073, 25512303635076), (25667478918921, 25667478918924),
  (25822954950363, 25822954950366), (25978731076125, 25978731076128), (26134806647016, 26134806647019), (26291181017884, 26291181017887),
  (26447853547576, 26447853547579), (26604823598898, 26604823598901), (26762090538573, 26762090538576), (26919653737202, 26919653737205),
  (27077512569226, 27077512569229), (27235666412884, 27235666412887), (27394114650180, 27394114650183), (27552856666842, 27552856666845),
  (27711891852285, 27711891852288)
]

private def supportGrid310SharedP25003D8000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25003D8000N128[i.val]!⟩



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

private def supportWords_packet11 : Array ℕ := #[813911581304568644831362453315112767272345965408263980012164222378833639386083800151869007251557208712552257656081605817885726467650179923857347576416069780393116236270500854480197519241186320688425974953451039364668505047985265884223986483199957397804384297543129136344134642082523524634560215493505430782097877092411224627466873265763313459234746716705747648938568368611561824658186903519254647211806302001002272,
  459349647502515118731446866878995031433471267482137459490634547074292206563660002827378806951081440950926267241542843041637998971152730142611581234782067143007588990532362673664381357228710415126881126066291212288285941505030641736525037848733191925589333431485308158746364041336000628762794558132862413593912585384431923792651988945450648638565843860236306297696780948150152119797467233189936428878606134429207103,
  897306078553096276137944189385674137671421516887755837681202592180537238539899787766676556180625437494051911773708897273774468139471190188649246313741049084728350686016384965778027046063195012441457704725686510054676024688206680294198520198788253731419616429806778933817610678846586792348593220369034095735754454956766515119085177041678837221546627057309136666574523527864778339439533453316284996695038623778817441,
  1076255995505884800179081198136925649627571700691160918495707158118985883002061405972981386894243702282283324378529182734820444610268910361438521568713370956804070701155818607782241139866163228871011554623034693995887217324853471564124775702270513223710471108454916569718894901847730291133851702921473039536323499021046508862606261549531175675054474377109156433891615435288139434046223291196899453534529006638640989,
  943949642358158453712611545638914471076982604094951311796525400310947866544381680360994998376217796952687609505290354081968387228821380747882899823327969398516248445443401330439217755473625424454295421788815282768186477249329778710084643599283164942534955944827840874223395016694034056390427565364336290782259044002763585301704902531630048510351803973689319175851858042149623115906405421108824124432345221516542456,
  718851130788498347591789208584438039182285594428592299302317029938568840214749597369825275121432304028724204403888676281272221218203252886761672444795597129085429595031156657178300178654890950179842984064494536094111777061507566084989403400454423823138955777785720829916043107569187978261017211445819557101917018558564961576602793783756969923174944968742309197600355864001466982442156565867235191964011696748516301,
  900188871535095768646138325928154524165593627465423174141326698097639103835988886264797967206412050245019935353669485593095573544466755863305746539419177473317987800309521984877568070938206968719908883701604491403317584628101029652103478782692020064304040228095366540620005423450651331174624226694226077615290710977543922527181639384912355273703212297582264044791197274467048037091445071290110064706496317869064419,
  948975212696529723090814526036839438800753820493746259322505659367945149616487312826002271417734422559100967664180407042399998665110153191753159203893003608207189923341392701027012673268856442725817972702577632601473104130014958560801577453885676655557328777082566352356168571819227937614818267863270866622450687898709208174116577637585733975316013755842033508410362551131158840912470292413099754428391584878158667,
  553987026941174126581040839835399664200737866590441378210559328509500126579342153062031448405719652059389814419246738889065960586718011052251339170569758213877694945403555361914223568460074640276728475185429816275639267533105594918157228998352441150451888911393339468957719974978171802264132091020482604004689850866150314811415528126257021559488697896475274208532125347611118986830277454017546860507686314588784299,
  535804794085832813164190307061145321733983944257119464415176854957490066274147540348104581826213645486568770002538501037540247574395451782485552936144344016893420574567080322173748545624369645509388056246055068703361492999784027918387332377200092845503601267528047823886779777612099439747041253633007006032380472862547077994630661353130672968541223476799303568103462025498067571554896529261046712757391246975353911,
  421295826574276998883354592507142759250360226753947811845335924030502147042258605239452346211813983504182484446961485357710527928433241668572244293351441618703040878351550417333667936426138214126287383639584851201798656805661758438179001844658939521316689447396573607798885899351451970498354017531770482274037637143544683685987751212958926526643600926002439597807713726664414140236624519436118885957973656565394193,
  831567718752119719893133022353636306476371433400524976280147717478956854458273627891822292167642288391286805728146219433169739963419272468349205256588664235346219304962973034572342051833977404681697311481842517194587293140614804559670449325180683272044521946478847378619207926546016314833244956636709505599918214911385830750346718978025195793313491012789161481720877767718050045558608496749205628815129816841794342,
  693915985063158789559663642860810169463485912892758738386096772075190795635682432999697386626665050086454955698768189053928879403168940092590887935243686325136681289496567142329237855872832876693323779877488279237560155302327993390113250480554687661814775834337381939777108430256813672157245095349770710040890592722111234445300626398510088513054426250536336299849945059247608648257921183859927662159760967975611368,
  395882260185128197302289280746242656247711320880512079026786458292832828008490132716857633053842517585458159277309248548192187462041068922464757779250410154221270698526155710022084752817262759629170771219550726301909101785596503231451669074401082247326085436308925865047558876498438544505115296652080585452329381258190641372467567729344158168142439470408564528887405202485075169529242588357939720697807210143717926,
  755706999874471247363946058497876747945686814616455779111877340981886803239749179791515093084295480687134558064532386321251189447698236307215444003549821969224769638934001939209571017277068149067140106139769861393673641510972612405527520482235813936482407582066834110959754798087148031346474466647843388669880454193621238653176307889051768191103495843174959925888294864831356806408209967628211401503092254365970185,
  436329855866717190751870734150742939863045912913950232831066674389716922655422234496451459524210221193618105702482452906943356997660696310745314451083653554525106975525985751776896075628978841270180640377862554032842849509752688596964863974392899269149888057781828829521106312931382558343264620555735423912380910208770655080518515376469451802128509038599414124266335848725067304760792327616978218859784159545987836,
  535318724203882159091705371828141877651751640272207620119781529567000743770797901202407238119629186678540702671784705820468543110178819204901019704047696156657598420070891136635330672222954122253403320274775730695209041052729519962603416024748146397509957529918063008838037780845220855468565366257553349428842756039130658508314246072402741793806075020310256998457451764752176337610615291982898246722468845532610975,
  580480960402305056384886331379847753474108285474719138115760061830672066987279645344906044334547762889104608918788428527800075260685240944054138860397433450918475033194869105723511069482969740357454254086203827264113024366680874632551726495764524041889738420960232583629677557166858920273290904844725737370547453199890352681506399078789925335017162338637857257225202719278441165408263864248382192014765928649821174,
  593351170239210284271076540021230372202201689281428246631568428971694361178510201872261803972297545970071305558298611790812597351736898506968676154329970636769414276190135506152970378242323878092268453715377600318741639554758109819764272365678280469703831940629114053453543361919077334267139055129429466047864738051708411088748288399583562889011805065925339516196796718594677475508511050168098568674640393528374507,
  1171491174914315443725176892410097601572266883918443910304515662459935041044355640262527597057490565762502501276184742342577260837860533026793171848640684550441609313352555905216446185139301857011849051233432496507638624832562973650262261780043041237543560662723666457386362229849127482266458648380717472259166270232261676398220077351211448576229412491712347712509501637361994728339384773966439993244190815560890301,
  998402937399014857984347594316677498371825507185932128150889329446612955331449762916360543354287807419196935418244988384706703571113320081092539609927806598393853518991960927586841418301470942107327522933935378445528804361533621377928610571962249612675318035609280716167707865339615660410689716553011720702681577160514222477059392260209848557882865601769634487822633226001995409149275655204951148558698382213773566,
  557316378767468234927741070553100688756012916464156356488932908693306708414190796835466596482497969293943541644418218521342358102834657496238333069326371648462156188818364029219527754164115159415212447804614363340522613997604809165584161240246927697036713007716561786414986530704720110836093632069523882233387047769291794673106832009379737629262439842193574678247175015009144645385595320164736226467525510062373299,
  1146297869142617196429447850578687841732560631215717884867487592527627292563857768268289217683152609418277518048073746295878755936317113882326194306808917841437978073461513779182171092470947313048417758047630318859403520145419132768541575598602810209632368750388175104355596311710668748194908593167193880657400634021364398751157034726247348015582505145954771319363688277490950087596819024079507439464662302333750720,
  623595487321335630508494150801200477538637922067812704574483054306133100786686045538268949352571942648014721817724367768979844525792548941116445750179309681455471286950182997635176240284284536011598614819199501764597574742454055806554843466817431612723123904183685033463830336638455615733645016682864655317007329379961087581655921258497361390200153039010566505894036266635573923413380425857868050439508990830094431,
  434203875545791351881398145070495637490171627827679073482866881480897075941526507416182454671002846330654008746888401368285890732239015169925060617849586668840378016107476296354743362403243437687401910676526923537004717884302372274863807483165247216334906767785827008902859012009261892610525346672648847088070505683279152716850756172896130253063330762017527055994654710346481303232190184276524596894357841639897494,
  793534921323678424848535565342839569710569256059223414005462589135701876749698018195520527859178508082562568033839229505398131086813529174612404771407699040872798990432151458128557568086716079004824096791763554451875917745413628524155065905523244356866177618598665019763076167260956874750602971468285415915165901339845820728916541443656805080428858465714635177937862777428819106990508392223555049214645160757729369,
  417812689656918139084311641035944908348895067747447740152453641825809144536905901627488789173622117319033293179330948270946739243621870373487280967810577305274491581169939963597564545684579777619394869870448331484662812224320259340282419783154727647554589054880390364856676585517988060285512951045490514619049926678966176382257230760423304684045766424551091928579994205630140349314347912649741413505515210158778161,
  539954227370236167145585430121695147338998804404279750439306270361739586500085093261281697119380844736228139006393188559203145140654849563797080277235687047003716075332848505839656964662029734165309688615847563840332595394608704350844745149655722126811628490304156375998503182596804384349396286492371989753047691554019767138757456082499621851785135833366204110873368282630356564435568535121271131491809557576444361,
  591284968999995290542149576423787293928492398178100343386593397332952481106736772577124360520423552781699788800148783691294796539771371299670941802202610472271842445354780655244442414969365954411169287579493540698416659930584455389149478984173029592900277355803253204202294635739087864260383793004471228142422554709870234074405398235466559960386792939053009819854569000738854103167296072991159315251767472176167316,
  1073203501269518457753847893287652763432802412892437179233711503717574547196994671551601332891412175492143762713032702619008742741904533458662171980807696297321804289365083637018584214521921654294932326741543527473988398981605211749307458637917890532391351378231712026893174542369895872177812803184841526614839310722140736144137845521805398667599209767388719933547159426748785892437921329283158591702667467315619807,
  535282494249907878368945409560310047921789090528783285518542658013980187751217329749715674278215425926515675082288822556008460058578588396456842403255689179124870177881812727379673515324938167549923585602506900107546070149316135027045335438077417017716146496592299900905730121799284138757713559436842593598935121139421032866929921684074581260487993095998477053155204564252565864003368034027177555251805512159855120,
  697818685304813799558602788748679658032555137041660028628752408109534168023270869620284184970243536179285324852189382373263705095440139871683101695735720029876498434514098769204918881000192012408604280018041547108515373583670306296162066736899896110398965994935594681105354367297447863703564426292227284847296142272642216864085776300753987762754929658679549496108754104613143409474408363360154319500687105302144870,
  667426610793702280068835799771135482552043250584537862366477271981083786470484446531544547820921543422583404034700560671971986132634395682925095209842706696261814642084988180882119273321253426742514672682973773792501937696329546727215058935523718064611672780342678254775598091961136890737386650618271353960612490168836346058853616024357158596549179020436752071374704567407768466083306741630800271204237495445905659,
  493045099042486736404584195160224062885831176607875077905744298287012953429279847991217899312393090875190716278159081326453284240038054288888864231471943543036057348889744137981492986398221919314606994428184545470307895254658994883037874626426494801381499867020729212791203293748019089330419589527772815326110994893308899630001461463658456557460329675859347366984872200866744415938189256482313542678342080332903931,
  1049613678609149100407169505951709112520717575335779253329854193524569000998294754820048815386030298047150374480227068237429332712741737092681430670671035235425178719986003167317281200628706002254099453534249983491665590014762790005419362560607953557219324902880279163478795478960550183795385583915612715979176230332377447005053754020685593596245564176937117480347432075620502075930958834260812864610069094675194693,
  959356033019102190684045250881060064712437457992963487718552511493562195037760285504904822711315453212385241494136223140393611209795534622810126269310845784782158136915124982905134088935215197002066879795442407123903710234380960428937607370723813910622143853430043502274429107278686344476841728888222189580617591100749881272142921375532873883651531086279793307325682280369913660067722633509237529172054091584301855,
  385239494621821427162439886108721169686977097395947856887069527096789393755980015302336816838795259289294730459157470577482525168154324242624770465143045071395531302314950503126046426252899738991959666371534038877458496727648267082196128674583364996674149462670944759632600396715553901767837265696401843461228501699200143971524406730944061306156988809329676726931775428022986595278152019274260556628678130972768788,
  409966225052908442502493761369490099030218335847629025797940444685011911059494089186254172709801087712215659420314651728852115603330558450054459083529887596680779929170614061173684936119508435637918271026867289614199552178721097867216596456512243892620333428143311377092247564664768210528371346023835256512392764899180236144444308567928174769734427962416794497166090466958646802142731180020221838666557343403215130,
  1042239865511155919574061166499858067301128192626105621189303262168999172302573250265166410719897956946451820335749510184117776903015926815031775265154733404212003975636272328307499360095461565408810640815643961046321482201547745112695091211214789910365970069045054316192088798164262209210969330580306632310387604311751264502460262469392867198585164230390366226524973967430703868193788114700349137104681401187202077,
  751151359952456018967422692563287869277563694232530671509031938060299509252073037789548767985421050358913173786069262748102037086572541929361812712313700473744257562978690749236088965996193927538198367708341091864168951150121204459733213146320030016001523203066329149396749510454231774284423947416516108542984657662798203835859196863228408664778524320746153064909473813480233244811991321603753413148787885483109467,
  1040885031791433814584460603382510321074746592344853572680511544598782404057171987859845738438191524779761612288750032645244176078342074675222137598551310156800987201938887076184212719974673740322454713965880548845503142973894897234184894219037603438266582352263997962874161743643240518131169564636631932238952187496846359469068487421678274169193202883944767283401262128711900684160288447443984245052386938132251833,
  655561937514562594334980550529948095007470810635252754693613125491950789640052003899244463691101886951348277561438400263169160763455841950096013941769165934833188822749146884541153457964969528149223616771414224843529056373377039524790116334741771348299721223727068616588858246375603618825406478911754394424641200144937489012855753737778959571316933692769861054707337975293558241200311129996917312766112490962410493,
  1077864051331487833940001328507072126864839156906601384250648084110798157470695053229528322876853631400795913884978353667396659703763245689114524842930769552374304413437645137096041172926238308211449922417090475835337265011002037321691344529149891532523528664608567855723719140477915928123464627714237458895091755350009765929147365891320496507782109228210451262435368815696432954863232632207178375158976328776638341,
  1067912243328057114785647874595472439085997330810303858739851410940564024125494059446261633549022537528417856060788057443256381067646933268723796430157105050943270129758562784186656977982992484777443536715320889703832133235789942413149538328677681205511191050557262942366088474623664834144179134352787103001858156133681825915258181052374071777397047573437676516111724067774035151842621078739436001890986822235937376,
  577723961347810067368578119805075902811876153471211559843911107226037975021515999324767455366128954266801995282292920644226397413510606408254009381533473127971329111720756039110686164378310160054414247486857955334966787466730222891715798743366569231623664084428018260242099349453339882085538326728795317696468893898379952960837952143417395449655286085945724534020582448559669378348012538220482019217225128999283622,
  1114046391455021056745717675192638928111285833029011876548838554531069622301246351447844791411576783433713140334539177208646931494080732092219226856890945809606310223379061476977298749214310743496092879455927306064249396967576538485220110305922602822812973366896676504763211046139182232827235220351905513058286329371544455053377860900559555969233096551444350099490603245693135318442298579960937524161438068678660445,
  569841371013832851161159901138561974510826722894102147036618051339828453444475247628117853394060666153750676698147663327908095015240163564286181444030482262612295596184906546887338838191554191178698545261954352830655835874006667153160496753576854550940159403949274656712477362246347828918474027016425732624787037830966989148980964538467561831227789643543821738185054401154628277898077804814484720305798874040323371,
  1112740050171629598744640974811541910548171047350834595123207417638837655010229626567670977171114627160187573460716932560261086997848013574754475327979159091635594762759975795586294242789960969966093135418926353771013612692848858035114424074428647084931179110250760172935420455532014093315403249351880143164497300039133589001876464784556951044269375027209045520131023906082108230389616609286585364821495264207646853,
  880390651405688208708089726827601694822812033270084859139128872897241680478625821915563333331385220603217188526861015036749197878852209197888935865360429809631324129926357542868163548977622225750097848701114899616048620190815647633997670013810991521399843006207286625593200039396954925104583481327940930746847665775416853819784636607782676182151572577596132028140268917794582382196485904821491470451666449885098930,
  614379315830413386719755676221875399091562874000911926409643426517091077706425593156515741766338546116209123123827034337128390732906762811963047906528626664883386291275879776085128895077215159370672567015946898800288306331504321283188292611104677555608990751860936775107696385290248073448725994840869750807552216091572538989021339380575074772283636823419460841190655986079454136685213122804460671399110492695186122,
  424127343518288119641104835733237344910036931054106294212053888177615991528503910447643434145971146134198240867218360492832307634640144752463095501301337931133254271847667346935818273641240414708385875506090750673398926940902510106275895148099060024885129992960449670611943520346415067963303728770843434473104873959878380575973871921789137855998301420029198112026027402888622153578208766152841138372236410423417995,
  418289414928306199239236511680652736144356935594906093686500675392048165248612798627521923953815592111280584993634512419059357521182310495073481874657427854119423855748386632645141129503655942716268283720905429367579491775626531197980717924477593298594517552268622851648371756442549241056342005185163860174121017363435082205833407588154812908662140578843035484984014471731243348464651926222670092600385437151920302,
  481114865809765807938978455983326603681462482090620903717903639612038018191203293211385881489843219129986634678475338111834896185568568943817389712228138180050469683638946779279413702997703147811542729397509820740576636594196522816624184230404120368259610773035955925655748959370302400265433973296294036988086979493437659012962846092337008246253542900876014561648298454313807464773398222174936491996622981413204221,
  886183601602747722088018031273809050573599201634397505180994905062659568049742127165226798539480013266027408580345290057313520211065343455812118847101944549781031998824505197326819274142555298518789628028981196317232800522344928884907068536723958616457215767727658555139524395108857869057745278455319177733050800752609763938714086399468597868215876792803152842605169348115076918346757281255507812886526375055681791,
  589688169834768101853411322174385319520335620045798281942212086219293957239263272683822846485923130427985039003082773986902276194017989691244592738629958927845070582031811472680455588727216668189003845291522456260878378624374078867467469888739460388242115126792603405280509751100651177246775621400701440065657452863923327624995130846728194605951573297218777170662410723181699170476950922747199138988040841126955313,
  696673244203891040530603899982286991058259945462609501907573927540502249511766220039959744929990381236120740033660225856288927054802161950801955820008257259917828980459174379905030798779435786247178594402651265308493520154818508143881927669726758131147429289598016872381518788993873456423690316419801499755747548627451505485481077926706132621395394559667661947016542817668878693082547189447245403085988935138096380,
  768115886791428969704850349929456004928432092530453487935193519214776177077329688678874607881352542501570112533865634432051755428848352846554696149862570479313804304291626505092080977679138615515729047803088833165111418825465314509107207342180163138903091529630542679269350382621820308310695572222793162372788995081379188439078375471057636090735704280892871412186785821676659291890684403426491228292134796479472751,
  533200780490885291401865559132933307702597130649980866867754314547135586613254591671017912032761710650381538089195913020387233692044178237975905504665203494634936433826393224265419553309211798946942821834025756188014733583565210013699496550900070127132385997930172188694232236648584601736728411067746431484355138417596426144658763682313276592419614523811589842526251457426030490271399391192572154679169476703249610,
  178887352628539166358580646080533416140845120232026648539512085670260616826346602074693264632721648108858371557277449638184761643521701422749130114523428837136691256037381278964477294454472951324158367438606710631996375576690782879566172481467478283632384433501753542827003909476783900031856705162412315751526903758859963893269050753602721516368384549682218255882]

private def model_packet11 : ClippedChartReplay 128 942 29 4 where
  core := ⟨⟨(116984359369/103140100000:ℚ),(1233198671169/515700500000:ℚ),(877/1250:ℚ),(49769881681/200000000000:ℚ),(1733642521181/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25003D8000N128 (by decide) (25003/17003:ℚ) supportWords_packet11[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(845531/50000000:ℚ),(845531/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2432283796163/2500000000000:ℚ),(2505131/20000000:ℚ),(1676109/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7108359/100000000:ℚ),(845531/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2432283796163/2500000000000:ℚ),(7048401/100000000:ℚ),(2505131/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7108359/100000000:ℚ),(7108359/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(42661523/100000000:ℚ),(1656467/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(845531/50000000:ℚ),(7108359/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432283796163/2500000000000:ℚ),(2505131/20000000:ℚ),(7048401/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8749132895511/10000000000000:ℚ),(32125701/100000000:ℚ),(1656467/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168759592551/10000000000000:ℚ),(10639469/20000000:ℚ),(284721/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(1656467/25000000:ℚ),(42661523/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2055585453427/2500000000000:ℚ),(5897781/25000000:ℚ),(42661523/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1786438028427/2500000000000:ℚ),(6052561/20000000:ℚ),(2027819/5000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909527545497/5000000000000:ℚ),(12712489/25000000:ℚ),(18104797/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2055585446163/2500000000000:ℚ),(42661523/100000000:ℚ),(1571147/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498901678607/625000000000:ℚ),(424051/1000000:ℚ),(1168059/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1657768340927/2500000000000:ℚ),(2027819/5000000:ℚ),(2027819/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7108359/100000000:ℚ),(24884941/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24884941/100000000:ℚ),(24884941/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7660430845511/10000000000000:ℚ),(6052561/20000000:ℚ),(6052561/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6303017374997/10000000000000:ℚ),(6632587/25000000:ℚ),(12712489/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6303017374997/10000000000000:ℚ),(12712489/25000000:ℚ),(6632587/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5223214024997/10000000000000:ℚ),(45888841/100000000:ℚ),(45888841/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2187283221163/2500000000000:ℚ),(32125701/100000000:ℚ),(1571147/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(143375191681/200000000000:ℚ),(10639469/20000000:ℚ),(335561/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4253920974369/5000000000000:ℚ),(15948399/50000000:ℚ),(1168059/10000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(871555810339/1250000000000:ℚ),(26456701/50000000:ℚ),(10046597/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1786438028427/2500000000000:ℚ),(2027819/5000000:ℚ),(6052561/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2909527545497/5000000000000:ℚ),(18104797/50000000:ℚ),(12712489/25000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(66229399833/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(66229399833/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]





































































































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP100211D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230390978102, 10230390978105), (10462450851236, 10462450851239), (10696166146869, 10696166146872),
  (10931523701419, 10931523701422), (11168510648712, 11168510648715), (11407114409036, 11407114409039), (11647322678743, 11647322678746),
  (11889123420380, 11889123420383), (12132504853299, 12132504853302), (12377455444720, 12377455444723), (12623963901229, 12623963901232),
  (12872019160674, 12872019160677), (13121610384436, 13121610384439), (13372726950062, 13372726950065), (13625358444230, 13625358444233),
  (13879494656021, 13879494656024), (14135125570506, 14135125570509), (14392241362596, 14392241362599), (14650832391172, 14650832391175),
  (14910889193451, 14910889193454), (15172402479604, 15172402479607), (15435363127588, 15435363127591), (15699762178197, 15699762178200),
  (15965590830307, 15965590830310), (16232840436323, 16232840436326), (16501502497797, 16501502497800), (16771568661222, 16771568661225),
  (17043030713995, 17043030713998), (17315880580525, 17315880580528), (17590110318498, 17590110318501), (17865712115279, 17865712115282),
  (18142678284448, 18142678284451), (18421001262461, 18421001262464), (18700673605443, 18700673605446), (18981687986084, 18981687986087),
  (19264037190654, 19264037190657), (19547714116120, 19547714116123), (19832711767369, 19832711767372), (20119023254519, 20119023254522),
  (20406641790331, 20406641790334), (20695560687705, 20695560687708), (20985773357257, 20985773357260), (21277273304985, 21277273304988),
  (21570054130008, 21570054130011), (21864109522374, 21864109522377), (22159433260949, 22159433260952), (22456019211367, 22456019211370),
  (22753861324047, 22753861324050), (23052953632274, 23052953632277), (23353290250338, 23353290250341), (23654865371732, 23654865371735),
  (23957673267408, 23957673267411), (24261708284078, 24261708284081), (24566964842576, 24566964842579), (24873437436267, 24873437436270),
  (25181120629493, 25181120629496), (25490009056082, 25490009056085), (25800097417888, 25800097417891), (26111380483374, 26111380483377),
  (26423853086245, 26423853086248), (26737510124110, 26737510124113), (27052346557186, 27052346557189), (27368357407036, 27368357407039),
  (27685537755350, 27685537755353)
]

private def supportGrid310SharedP100211D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP100211D32000N64[i.val]!⟩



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

private def supportWords_packet12 : Array ℕ := #[971322637141335113608502890984811834065737853779514404648385903243914577743066115610203373154028040956916450409408178429294505623702922533812012214597567684177022780902492316525295484907248506929232385421022384071295883733455134487306501060268849030006586496030598436471513484176481339601864215457883995487833103551502997056246419040762960879567209690487453821384019857825153258554390791521483151335169809030651607,
  1024193170842853762577223570692752181609395583813659820506980715255876777652752357611257858230185309205074284249882657163207535869941568171163772402580496846666543499138016695814246247778289259495085029469004828613355720073319154575587351504875565267422432972263832822721518137942228391693510611822345055573651512830309937662157463798962118666196080421994201757541055336191676796613745130887183715758176876184723847,
  406295642526027386960886798443410966637367577743428445933243499672631514477679538030991506265019638926044128283591770782060031400140736320199252784591663799239249213937855740606309102508395186366449212529377447179600357314197191831428894428604804928821330695155624778463488147732473622901191465485167102927554114833140686560629532997211162113017151161816527584533957886299726666626638775671028656022159084927293909,
  949504951757094717591210717720048891033561521565639955826589769072980599551728787742645964500146630104638102451475639014411546109771244301075633326194096995855517615849361135479258482859410732522336520942738140573442482266398852099525973999245970565313501217703726510515285552938682147713330321674036797943032547847161257725864268734789636726746341182921553625296395133769561486113168068029342558319336401641633888,
  845527953481840095135774450178486932696495748832093857743746622241079243357596360908003736450891563964751267408951022512344505472119232127132068181627646064098222364361202965322431229885794830777230162618822858305919621671262795093321973249349691837983904372309723361500747596478906640659520826760324545019009412551177984325012662246966617070448366769080002906630018820311604657093818115277668678212712667254196750,
  1019382403781916614905365541060817705678091922403634991601347271856783337898301739461870968432123278115136385551295220884230220712422045418250629265251533363751902516476408591051074427192877109156207228579245321697961268865145850289141111837180343709446175321466787017015192731956714283353525884817410042444962368583836889412108930990564328398489373955193307311761632042327909657286229131345479781553367606087430452,
  888953190111368643733796553063731011998788992981217459129858009035202260532645886280468074995878988366496743810448318642128100351883451447664680439724803653386224693857809922011919124853237144075963194573824440260339807068367713116744127660636653923688815652847456287542850498724725027155163642176002197881024840634840720205221437568336055082131551712756595285320892122254564896848911438877320278149105501323993625,
  981493488789109727415000730271593717110301963282593467431105952825188159474977809715912462551474631774666557772973360650988861303838747594461291949113250039725134882890646070849760656502816965302612128939345333667079652400170814035721169852990476629485903804549009230907812028057943359210526059754197544590571298002948324053887668564701181570939368253583758799780212486352226609155894197332152491545767670527219668,
  878657300371572965250664571873924946550919355134789885355378867655890975433355909230176876097430320065731102466234806166963203615482238508022664694176726508871502635437347956273782865178455164970062513945244891819714574170946610784980950025659680260756315307861799024404895058479297984146087259865062675021278147012973411235457876497760271501970289476825077512915452410312826674101466630764685763118480989600591404,
  792251974336595738842951368286073014202344516014790965344027984196146920268838071696939954212070382085746201974946507649280494836414171552599121408711380517190008129874526139054261009566585537070822617437534211084508405817436419629175898400467359563595558957387534701978871133013487048750341598167141250621413496726170332764891573286876603299026299141710357063257460513337475897742085040693027264295083945159233680,
  670568633012180169461873406695669900655900994286867845896913368970386595177604027913539970683516425754604262431714800006912884768584466491501403271779127673704258025128795450297727202862507129421562202640010763377198562782329545883516917806944860592586069585701084290813920689231190196312446021369702214265007662279881295438346273289135413208100148290021748570149323237964917222832807017811651828385770923365901838,
  1041704129522752060210536491589834963103113264608875548639374322596886091897412738287128259633935015340899631618810468031577777654128572673140955049114844113567766886631465881676444878990928561252965403760579928528882905488036699939387809128326304502085608372105844432808456233680810155324548256024001224241549594042456272810536206207443479061623242522291778682319889207796315231390476052792494485668606961618132119,
  817388814022809965162333745618636839353257990574959407720809742432422822037259569183548031429086587962183194327145876790073938710677917262205402602059199896765723100798409904965320963545639988614938239862257838486590424051749172827376928103772627592168411301496407721345713007265706275728129154287319963874457748677023194404089648453072205685763077938949119698905336228028494138146763162053405831229050038666588526,
  699300044225675937799979880025013391201748509584496151269645480903393530593112832191838433436146894809227513173920120185610527290419328094971949102294391001452435049350253964740418439802535829393425899244080779337011808660038821495371169388692924066209508424578592387584097893668727203791930555738110694468523278921666875058573837407631120390495520237809186342935604499847855653983389553372027921703223078501422772,
  782737718986349834879114648734995149405166803590806114243462156685178957553278184305346620312813870702434165363602998193233917609753104558811872364511269712765818370524428594194689284375522199820651130109102268856220479648316904113880069954761264413788815224436195108431054106431608270705075060724667337197975007381714144764325555819595097457824862577420775855348834085876994244525345555332663187142932864325191839,
  937256980553779907416230017443473630206336625419935020823456449767365290230993904721909347074980947831902025550771213180589887635324990354270689839545568381177447832404428069671311386610185893850509854309730165608389299415716603338390687363662431806374854289730302030916684246993398878945106878995852389258051255876692058058417711278314662613353676366538732597969469414607725013227977865366247918540974448127231540,
  689005771167180676241087009296055870656878388058837418453081100802278287108436904618287383754011838911095676505775120803404382176867955654191495961827958995444847275368836503698625105161084918630379919215269056672367894289364519944869534534072736914019974096454954071134536072832206590804270891527189501822609367518316650869088067782935533695230431897110402571193351039448880440654564510380437413069848147525724466,
  682540699980295480870466983158214502949477443550410291541730641619368917153908074608320064253562179691838893535953425118331454603805684050058812392530131680355525514992600845712611001173353791402829237939563732336587225473207096368942631160580968588493509184780021558215118880133805163502362363688576015286057890595332169864161684333443684142983948010053331715444052743351930948154330204202715027102425059515537307,
  1010626940815158446553920459888088079665085013222428870170454731373887209076320956718106355720941294932773432848494172539016928618206027580480337137863758556430552302053876610990961297403244883750556689340724211281254043333394488592846432735613569288961640107609663792812549256536334132864490981669522218689202098961428810997613933113644261673081971187933054855644827081549347569092084599524514976169109567826267184,
  1017375294524915989057998973725275895375030348816732191093934609391138266194794204216154313176475907526293042570956019175754815475915662568830497780503947287147737437339100016460363696098267505384510880652995198854157937943713894691393017810898590612669973735297972824374034854594773039497464760992072147827736894737394383626151440270659171329285653625867623876360398935330576344018795256589089890267615294713805036,
  602713109887980997866969402162096022549101805009409061745971253271625538610908830517416625547823475714319953285346658409266796571678493984741343761997741257554121542087850677682560797119595940934411691849718333520652339087498286596280673809783814515884312395901767432207617914145194658708454151108725451891883898760270448037126281951356838305053292093117460964326560826467185044306119663466980934825410467638945016,
  880594403494355687829636868893612429440942589353259530250207449057095237756040157553956131446541000185385076167651274802354662552075480925834075703593649969379876950675459780430919278296134816241292284329529253312974669740573463885456609195286657518217751660055074284959734278107550864288037090191588709651294269591951383026735520281266690414437612613150829353250414758013934889251856778959249512304548307197764762,
  885277427799490805072777368554982198858604856004092037700898543127567534016980863657012356658969288957184008717474440323404140359021258120527711256157962349652367890127638398145045132468313504018154799660445096226192744220991909367275972998310951007853840557787453677130904497460530396147855019816591064436932158758437823194796066774303192947613987831005357785171076456138048942764587590052040464424063165666721119,
  1202556482835649641108095502987227316079529263556170829195202599785008191226428553626047213110405638543985812511240771636093062222911481257925650699387321682179038219711787897558145474109362090000659518658020097409843151580627834766654164231055344722796700009375289978995234103728463360241818483905101809696659705251522811225021002146224125895828504124251468210509124230585687595373488172150551921725734390608453530,
  623226763676382274408995888042856261670989866668073707018852631044230452924081431967140848563003665651343015781520265278253704496361162202675012569241945165151204769081599510152551057772536913117131025642119931885677733465562228213275580447724515550239891592504395620319288037234874637698646827054685422017294898042038608850380137514986326358718836857103106145208549017796758640275087923587029040770719661283053276,
  652601758074930117526239982970896466732706366901161268921945734119529125711286637835912530692830275764640656629055247593773641292692515441141576229668971889867812413638086814941908712843349239787335781941127503802636872315009593573801795391052872431137593074395929496659830764696077890951758014608049375469870591399426076939878230802088523045244562347981961272591454540094835117370326876220340636150008505310596073,
  642718888921078544375588257769170412205702299503133434322222921934607975829787941102396448135435246061976749423821463015593425314056590259871926822369443798493754456082279477171923431728865584594355039956956490553227982089072359089023355725701464651450975309308589254963971327340075714917141334208610420799227556529550244425596584977703737847015847214333659507736957175154452606550762236191212785069294743542931818,
  987185753625311279146162346357297891137410615429815063737017772520829598249617079166939655813807248106120468004121095126111332628630600034716861290249831024099862047442144261719088353638419853468474027024354577273823791511482998231263426051673172030476555923636275513457520119682520581953393530873935586049262576795835148795149354283771905173424143833440508322724260452370545354041884527476298281116838436215410681,
  573730781796832324689697103395133877440592491875136019732632525910938532342573476369948919208039351898444840550626118600555675203954688582384657308795042635935839139404444179932094626483078955251748553905913349065158839972717485815704628331309127637214059806757769460262610501087114143677000083375615415903872568144711663594482575517115846039420467328876037233757687198058369526791358865848437343336942373041114290,
  539986303449478453532723110787377553966581568550169964722490224016621612046935168676560150511338424649120350801840283753815880873174805622076044126444471949050255109224100368821258476939605606365390081970401776714273953339602328787589773431238430088209293245434938779946691412849674442956545848088318390835214682347076650767031467350986191139387403339445082598141936182716234505143648246671667830786042054464729815,
  1101654657335175787201106023232854189550931766990980563450139581878582127165141795188274822877506141616995869490617577864408457292600208957517461095293075737081844886585236932231526650138735551600183576636878165419518013775972580701452982894186776464967242114200749176834535513530080945649747808660162534054756879723243392338432018042392999519791742754898524364439159217985660674093839630851046493447075519185184586,
  697710708641370426031418285572865075607684610455139595939356039268009924556260018253077562904470224683688246214283505038419000861273289576184429944156023868883889225363111624850344795380892348869645401033409797028880678692615164409684973091077494068194863076788113977793639210447166630021381537394830029515317852884085379748316462065541732163227949257857079093868136766350027450749243130087407422550524105223810379,
  881403395258398664296609585529374410348517049215729673046202522610305033987407382582571981118138569403947740100333157146727670325209379482752624590394754002885136000085089104667072454435941985001185463238561812927519130979440998461975058048002814322334555253200651764766221167685314632902832435717620434002487423581208738931091136427932912615174312996268178935398782658886961949235520870875838551174072210804878261,
  731727226927025583585567943425637537147203638647307739635889086852995383473828254652715859107645817562112758337737714683329751073922974032194810396696875419755162247754371275997153112021560407984852991300237890814005958450603512375820109287896836858824027237255286587493795325887865171968411424918258584716075229603846875538972596707667352044916568560623895119802175071141389703553027962589468460975133659621772801,
  696056698701885977950158231410715955825979166008896709848104205696852469683012734806622026137265654899713893159944031778975214525285883204381297194379038292376481148572380275192936224443824221430090018886553206838970813205085733068699417756812663298668972013033758382395094285531235227750177865498309661120777490210541486365222907221319563906094326904945432040993582324661027465627013287404874055515685412278417137,
  1098222870418309941524792068767547469526270712473199225932161336725320764117118481491851489647018181377339448931138119772553600551410289228029920067619698057571838617350330890233494538246977920674584749206478192759933709374959692330825206829886159545978117776537548496627791208486425826807824296885208775496626348703528934970843625119356631638096735428068593669691682555238581094728743023918696931597491174367043447,
  1036011242884941987005647033931485939664916424808032293851635843142749559231229444642630878799581689365149983456185535224270348310831253109421451554260227548413952730226129706108127861123673787889499627737175953191571467629388797595537226864802109858257329626563134018927543463849312538844480146063585848618535817390508300839924620197297963405985365468005690219222262841951362446089831100779014680671409373042284992,
  995940671591617146232400200573846267512475477457118908718533204728310611721061133729753157602939530308740427980090644822485942867911693655784919503728218496469678191915631253059632889832335471143072964950514787342928388953395511215743248590132895342069581235723956075033585882002842403760535330744619482623425109988217348217593858243339982393495964784543229095939470609953612981171370512275551488357953762573431274,
  379298012978131096592409111296597036728940622140735077248153910635107614434537397191457703078346404435352156761109437267430909270069319096581284211695418339558522537354513537443965094819635861234475219332007605005927835654901345957553279995896636569397184334957870414062679003798803512434914417157281943080520349009074188626656191394432664846070282137430197630568876482153370472548758132328991326372800060121944272,
  1048613597801313914247897016187883018929658483029796499607865785480999823712428933151347781209495377279693198682215826251763811959943136415699811817487617120129015876667288627852923556110188849206752590854778128942958199846870325979645051107983142731482943027677062142630116027932743064866735804209944636931170278847679715484296028189247158717934980859160204052287054144745046058518009661082290110490010889957669338,
  546024303997791091256771758368832761278513309668281063255893105506976042810601940375020865374602550331361045769691898992702071164915362640891184388256798687225973608515641833244174744672607867515403999503088308757094124609587580834292797288270130689606184107399338903360802598800984766893924268914501692203200385634352568284311839049778626802282087975096220446394570139125858134759378721054492560013760469349064628,
  797252994459861103677595738479370203508705647115368588124587696777907144363470614108777640422140242722583901729909323327478875603926408636504545554367167700675971560051177848316833704828160439815556119369375226472475238833822952734729593417035655603166450118094569376163687756392670715668900583747648120881402865136718478489266981043513061913481101678791705810770237760523522336907914425336850272020262421521680487,
  569012455483814133884964979940414731405573053547737872300410930472666992945463525802177974702474892358146242777606402365049659372108900815992653966230653935694393885263094345915445328426807939282681869483156760374910282251173964294114127920242441158617114330061404214860766462130071426242037614450738646677467837588396032929985808423613225265835429926378112929060959797896338273372048602693219775536756007913610291,
  611508969690267521117237110813712880305394944940437027829380036069550008232879746000221256912206954092333999727068536466253755219007485526745193550008969243655365975358872173341204639043110025840711650822940704584678650808721778126914971944238148977702476517644255050726946434464768101452169261882160311238172055611875635236653635011118508661114836745502297259033392844467108518231411897649711570689476642897421257,
  801733231825628037415447598923975784435854008375711156717856410594053772691047033882061342706139341754263830204504581984071395117816819658510801054286151335450743295062977813758014875077776263771313434107253764939214099583476327243469957950841082877170885248321451233592417022652470180942496687135554497740255423075836168418373378013800734527629644220669546257699551799239788178390486912791880737995065792830202575,
  579130212093296933079141919682385734586582300622702932265946877954253977685558514010478008644061513681046110572473104571562673598745855320351407115649849749420867374161437077923438886564885219858290247115854187966352664514582470534834747052121762021078102250412681942776134428226105279844187010714912882708993236716451064997880207166873723588709427362076966085348989220370458414055740697971912893316351143022454204,
  1090616307358056770131049223393947004512803873609345074269756055348892361166066191256613481896668700820201774312824037945946232909927766094623616218465131709046940784806904033318618710373305599442182352354402314614282620359520062784599992838097661912733905446484583444128767932429457067203532477436638155835367353936481414152654844019667875275949170469273443906888561421852188200743743967922998111763383409840029728,
  672143341223395318914707350478697806236528748555950506655389608033658996425954459937941155746708737445255914892510739777662331403528061341838318582988414526551279880914612864521806785721066613546954133477683154630469617315941046197553169289356651537778819311867867916433268026735444694438366280763508864884202745864160882804429453760680753408613964868861408140227772666309537298599048562735854433479111069659881036,
  428378253355835314371838960697466431710928037961110251421411186927308915769746465414529308257626353407199590877979912907377918828339310575347725864365934217862907259177421072404994641920291774301234963577309099893518296161741556108483185058021288079863238657536128471359458473922771082550645984467038457043670720814954180526440253513083241554668030746926886233128392464741671744692102152896464291538926309650590632,
  834471356450679083489236248963065314480117497615036880512165973461945923513790993568059355992566752240494044503697471368259597209269114757591251104229613123716587811071545555012433322128011131155913138217174161723069662275501352562510488393197696751369759783097008109545318055963248012002706869998357922495042545941603255785487079483281028995607725311259462906580161814875453111779716678174259853261084032250967878,
  761086438349617302419716320282022756736631927866813989189221613993761732765019632214316241845360325566262430709347276074325667348525487859903766949456242073979061484665910500441294306266436154124320082520569250166584118365429540215097235623599867959213339634356031611883656045924978488964567900768706302938117954117314742895870604329658420596790790483183202991696908515576579400496579406631642004116727433346552525,
  517133075676665994491393710732248531580608647883560518959086509415083430873594678682300813490953016385054592618512547320734261588010981045158335151212092925316275767607750838200050986612208655168185002658251496913914772708160199411186589648406262693756904268795784629339535013462705393224827464599766791045870187505775565787492336661901805711697264014274108698000305159309619571373752866002844324157318792516592518,
  882078010216440525084156251900292306773523585651400063450816063566986598132250781919196521689376986765615122869034426172677430491940919048434778970661606309487162585951645207791763779055594321508158555711423750818794248241338358149993646874905103261098455984283532576899153445135406353310888962329250674896977901757690733925331020290946268226399186351971489998106168548757908971045930257097262378776417450422624807,
  1078549664444920066620383659108598338209614304855055506938810640054146265136212838857359349486965608538882950130940995913179639312218619638419298330590658228516335635070706913372830585221026345174085814070733003359672286147695842025516897941333425384998282407186702433489626506492520397615161245991746341778381652928969305948112456791687638570189140806922092050418054069856685547960013376268996246342317231480778885,
  1104140803346201580258991297585060928945991156959086915552866029966910894848823181409973222718748319932001835396522466784845637453185342364719654650633700009078384714457139035387289570516294680578535286677484545609654674083321646005060659576558312271423275841241854219407099419723607692451487467409001190431538870555434366669381973652989228374560555082334080458532422134282767813728695146148041609333821589678356480,
  1087753709361550073007113590270353613570322382702311771107854849348456583321154391123137245591856470942408985751248435397595924261950584679921137289129930864069033294468321538445843774071861017897282211374139079250386803043396652870938764190404982617955522088370420611281159504297413046724321620903663824316164541181945408350574140558485008799071915371621575251968198663600163275042605808782011965207125185555415029,
  839045347972706366706934540776532552343388796356037799955114322326265739129638265348876617346337281399187827426369973976968360909549130663132944877234104658887736642352742473496964544471196060194525562700990]

private def model_packet12 : ClippedChartReplay 64 904 29 4 where
  core := ⟨⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100211D32000N64 (by decide) (100211/68211:ℚ) supportWords_packet12[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001477/10000000000000:ℚ),(1673267/100000000:ℚ),(1673267/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(121630450673/125000000000:ℚ),(498233/4000000:ℚ),(829291/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(3532273/50000000:ℚ),(1673267/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(77843488427/80000000000:ℚ),(1751349/25000000:ℚ),(498233/4000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(3532273/50000000:ℚ),(3532273/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(42594919/100000000:ℚ),(6586391/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(1673267/100000000:ℚ),(3532273/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(77843488427/80000000000:ℚ),(498233/4000000:ℚ),(1751349/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273472637773/312500000000:ℚ),(16021029/50000000:ℚ),(6586391/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3584097594969/5000000000000:ℚ),(53147781/100000000:ℚ),(5659821/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(6586391/100000000:ℚ),(42594919/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(2354277/10000000:ℚ),(42594919/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3574071782469/5000000000000:ℚ),(15094459/50000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909392332469/5000000000000:ℚ),(25404689/50000000:ℚ),(9038909/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3316316031201/5000000000000:ℚ),(10124787/25000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(3532273/50000000:ℚ),(24829733/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24829733/100000000:ℚ),(24829733/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3831827532469/5000000000000:ℚ),(15094459/50000000:ℚ),(15094459/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(3151726257469/5000000000000:ℚ),(26462279/100000000:ℚ),(25404689/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151726257469/5000000000000:ℚ),(25404689/50000000:ℚ),(26462279/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2610738916569/5000000000000:ℚ),(45848993/100000000:ℚ),(45848993/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70008995227/80000000000:ℚ),(16021029/50000000:ℚ),(1554967/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168195176917/10000000000000:ℚ),(53147781/100000000:ℚ),(664141/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(249519287773/312500000000:ℚ),(21170389/50000000:ℚ),(2323563/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(42594919/100000000:ℚ),(1554967/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(531930466171/625000000000:ℚ),(31815373/100000000:ℚ),(2323563/20000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972738138447/10000000000000:ℚ),(26433091/50000000:ℚ),(9991361/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3574071782469/5000000000000:ℚ),(10124787/25000000:ℚ),(15094459/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2909392332469/5000000000000:ℚ),(9038909/25000000:ℚ),(25404689/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

















































































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP10041D3200N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114878601271, 10114878601274), (10230174524075, 10230174524078), (10345886056745, 10345886056748),
  (10462011507674, 10462011507677), (10578549204925, 10578549204928), (10695497495857, 10695497495860), (10812854746760, 10812854746763),
  (10930619342501, 10930619342504), (11048789686172, 11048789686175), (11167364198759, 11167364198762), (11286341318810, 11286341318813),
  (11405719502113, 11405719502116), (11525497221388, 11525497221391), (11645672965977, 11645672965980), (11766245241551, 11766245241554),
  (11887212569821, 11887212569824), (12008573488251, 12008573488254), (12130326549787, 12130326549790), (12252470322585, 12252470322588),
  (12375003389750, 12375003389753), (12497924349081, 12497924349084), (12621231812817, 12621231812820), (12744924407398, 12744924407401),
  (12869000773221, 12869000773224), (12993459564412, 12993459564415), (13118299448596, 13118299448599), (13243519106673, 13243519106676),
  (13369117232606, 13369117232609), (13495092533202, 13495092533205), (13621443727912, 13621443727915), (13748169548620, 13748169548623),
  (13875268739451, 13875268739454), (14002740056574, 14002740056577), (14130582268013, 14130582268016), (14258794153462, 14258794153465),
  (14387374504101, 14387374504104), (14516322122423, 14516322122426), (14645635822055, 14645635822058), (14775314427591, 14775314427594),
  (14905356774425, 14905356774428), (15035761708587, 15035761708590), (15166528086586, 15166528086589), (15297654775249, 15297654775252),
  (15429140651573, 15429140651576), (15560984602573, 15560984602576), (15693185525132, 15693185525135), (15825742325864, 15825742325867),
  (15958653920968, 15958653920971), (16091919236089, 16091919236092), (16225537206188, 16225537206191), (16359506775404, 16359506775407),
  (16493826896927, 16493826896930), (16628496532870, 16628496532873), (16763514654142, 16763514654145), (16898880240329, 16898880240332),
  (17034592279570, 17034592279573), (17170649768443, 17170649768446), (17307051711845, 17307051711848), (17443797122883, 17443797122886),
  (17580885022759, 17580885022762), (17718314440663, 17718314440666), (17856084413667, 17856084413670), (17994193986615, 17994193986618),
  (18132642212025, 18132642212028), (18271428149985, 18271428149988), (18410550868055, 18410550868058), (18550009441166, 18550009441169),
  (18689802951529, 18689802951532), (18829930488538, 18829930488541), (18970391148678, 18970391148681), (19111184035433, 19111184035436),
  (19252308259201, 19252308259204), (19393762937201, 19393762937204), (19535547193390, 19535547193393), (19677660158378, 19677660158381),
  (19820100969344, 19820100969347), (19962868769956, 19962868769959), (20105962710290, 20105962710293), (20249381946751, 20249381946754),
  (20393125641995, 20393125641998), (20537192964853, 20537192964856), (20681583090257, 20681583090260), (20826295199166, 20826295199169),
  (20971328478493, 20971328478496), (21116682121034, 21116682121037), (21262355325399, 21262355325402), (21408347295940, 21408347295943),
  (21554657242689, 21554657242692), (21701284381284, 21701284381287), (21848227932912, 21848227932915), (21995487124235, 21995487124238),
  (22143061187335, 22143061187338), (22290949359646, 22290949359649), (22439150883897, 22439150883900), (22587665008047, 22587665008050),
  (22736490985228, 22736490985231), (22885628073688, 22885628073691), (23035075536729, 23035075536732), (23184832642655, 23184832642658),
  (23334898664713, 23334898664716), (23485272881039, 23485272881042), (23635954574604, 23635954574607), (23786943033162, 23786943033165),
  (23938237549195, 23938237549198), (24089837419862, 24089837419865), (24241741946949, 24241741946952), (24393950436820, 24393950436823),
  (24546462200364, 24546462200367), (24699276552950, 24699276552953), (24852392814376, 24852392814379), (25005810308827, 25005810308830),
  (25159528364820, 25159528364823), (25313546315167, 25313546315170), (25467863496924, 25467863496927), (25622479251351, 25622479251354),
  (25777392923862, 25777392923865), (25932603863988, 25932603863991), (26088111425332, 26088111425335), (26243914965526, 26243914965529),
  (26400013846192, 26400013846195), (26556407432898, 26556407432901), (26713095095121, 26713095095124), (26870076206206, 26870076206209),
  (27027350143327, 27027350143330), (27184916287448, 27184916287451), (27342774023286, 27342774023289), (27500922739273, 27500922739276),
  (27659361827520, 27659361827523)
]

private def supportGrid310SharedP10041D3200N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP10041D3200N128[i.val]!⟩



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

private def supportWords_packet13 : Array ℕ := #[440268859081553189604449586734547044847080056530125874518378317969259352777063974549010050253629250425236856595791272340328530351675102983329892402000122625218152799769997810355136768595877971589839144919820856941381158027961135257834680803488426926478679670281440685526600730584274029740566253888886952366007986460592720583829295075934918273628927473423378537056739366683676991884362057535039305961341246070373752,
  799715511282377755884013810167600219118289105389173351518752449531692312385693194824071487963782167378007135562532794157106900409685852762149915197872443180382565546186488287753605369587228192341800416692281312816661022620382502345933650297645374805499700291705608078689382406509280146536475938853497474547567876410450386101952821649245690615333590164986286191754328802356107976755544720586413247877382571870503502,
  897003307970102948034067034490177166724933184375937368640368209913660668594785037587095863870334299851689235038946088094637187334406088559196842985867954246905228207022428464376478545863735451114570511654058434288824855153838711462888400030421976417474047890776467634624035510289732924703210038329608076309462962389592356835122827584256250534963151763147257494646677881550828941196280387735575858246553721295765515,
  482998062615599114754138041452747631470637591953797309622847893430147866579685283878898053292940750657821353930805172686912871680262096021009558308689157561847820313545195889607947376038041859213869007887311186806023956965727342676726857020743129240331040676555084400101192263141102362843912193587349645374136650397813039949542743575819736637951499032743559330705984037287032405310414041227659134122721013310716886,
  481315962964425415836363066481023093259420619713951514225320390265499415993441576047702700377345423625146396722530919546601922206759117357219813510399095073273506468238811244975370609772439463920014167804010551232820231219450089599646433857836298082035536544954562966402372893663380108234397094529141122761337740930042370332626258240386540746425883717131438063417299688615478784163050992445348238504512646419055304,
  717953933116796179801511382267321472940246104291126534680172590865880086444058893058261605477408882932406566308864117583148629854981322637406527088953715362445765984279811313064221834803505196387110608971853614646560385507722309399086054799084262106761779885437008777981471606014468216323549798075547394643464396872980213821313410951088938324388380392269100585899991331784167497616156609579943666937402096492607244,
  468320905843904560219604042655198481117137558636281204612598381697813072069380182710812999138569280184854094428446578442130577117042298058840794113622172160327128604732414029848072850192895885750307259944915213041767155772467535986197310915948393234152923943492959430341609542585614804175602955168461492982826958539833845805057048851847134371378471226963214791790755219953965291746792806349765582709197357256384599,
  725643952664062637079614192592458605438770851233384895390067833360340607086196938360363774550899108647887769618599845129448463128251363538348186621893880695707476246831218256977863503727849017538083979416281130899721969537704115596079732899120363552208742144575931033048531003727985289050043616784927650932360467059330456927967468994970986646699083804822363481132104570087664292378476005050038388502051524869519089,
  938854905792755250780619189251244818354442762773949924960291358059581956085097639392968736355214703613975774745638042169665173871411408652080699897167378114866638103424499876812622888879277695985771754995158466933380693725480835038102690119831911901732207231424256364225841080900101175840678008867007629118080964431767152278889741885292558659383663578213585607029933916817133950813435367818195445048540704990437139,
  997225122297019611685811031670815555285121428386538928462215527202407009593236279476710209622601080969630046096815082951249144054785459892124037403623028591505932932883543231466754209206544508010948032239926698623191498646268065000803568178905328136155228603403016716421289682979457253300567434480452039754903804316222278665893481769082739367774010356485268516581609480923729442492146890208105166285552209941192692,
  881596180220209742977615436232532292425751822599728499654219214041299175491568119967429700759128460147784185610873479043353696774238545660006597267566509687340396737824777462781846872942548618650051636309808485930793915468866450035051235504378142664740058242929957753542377263246780468949616949357169873954277536159583648618080373710035591528686247120962568649951846382302565826961661852941851224673964163334629601,
  674725468933176145461391374840523077886497768025803835202806935805983711870333632081946745317585398652140089988348537622656888668922742412438642826300419185876674996582345631524240382316281013939243985825531859671188079303381188029905856855728108099660421123826919164553382109065494677413080867879682347822777984522163803212186307808023537953824253281391982173618803299574066050349933263571596997475963950368498252,
  397353776471980494769197245330754568150763444096499415565493364841492970905050722192442232797489851965835233998276683363964252674871810907221855007525457173206552440691254596093006204787133696325730649355135173895936773032616300474923649537935151751862698232881870335228673696726313872286829161340872418159750634138600706128791944333220580126611023406652285542988846008726640100179923748186860014591943740213592567,
  1071057651182818284935524102769332467923173469609071306200826562574983881778435841958744080195727045402000644836298218286618153713487151527583759225711906441544952681958021431124866993609169269626352256215034525683085562664267195929744162665105878299410139029534036075390728085674183656599000961666098737582783365675284024505224652202451359904169242226890354620747889816374338561356216377411769008831397940926808704,
  917180675895621587255075103110210521437306869406139311188992447519053972525162590850976630057955041081656924192429046659209048533619410159566802573590711505876099553097249453275424332386312275053467381491783599191162791192734687186687249555960094504516290377000633361921934329256439135457375653256803267470691334254155119543539106148941869049212813679029008819490322230943054290648359651091139040986460890618401512,
  522451831748589034850418788159816502839236808556292821266098265002115501643215157370043169937384037686965132684621270453428238721089361230987290964833114694391968399140305209759787617607643806835157926611507211739988593252895808105158973266330151673506007658035350122595352795747824375719658918288081328552586902028126527618696811689023607294383658587728400025111984898338540108406840191325836333685516534271089734,
  660653688210074291503945123995335309181189303403400086219847925766532819259610821879245921698728377590193671967520303666887735395000129459412834493446851290658661695708397299678578417500404126339100502748384909974481898523897353934179417169362168025801551986442670193418750866327298253162118481283269434477274945860581142055887241517560673933890043171609729185104085727888502339476778410486073364657098279798767778,
  582237669662071291332271396393257944298415511619747140070818487542509529751638029045953564689125950706712262252195774367000082175884423300618329012889082799702482947617415626881571519135377434848698797696066854674662976701439652919664239151761794102686375354931568655602387768268335887625452420621606092394213071364281145723661865123680228254752319286585060090482340084555137887143531838638427645645717298079577114,
  572989765002497589613572241845729767246157313361066654010146397705202101567660058201743279548787246632335914750017622944482279133242354375706784263160885483680662719031789648284280248511984873711836080716837729131443622225055966923730184909525224877426024830145939175183719748535531188919708811950866450347003706166852653287924485483780962710872625382193652802562861725318012808679930411399426259742328564167786529,
  1165779930697952926140516087615854424165349720833419092441851555324503307456302296574514802374467432635186858984089815171190666469749529816820531465408529044024583924132172243601586114315494112004805563831158447089492939824028939904470968718342872712079609019212631950227293018569516329738064159909303563264844144071041711815256130167096898708582803507311042044292836646436258720850023558760050267087383961212705163,
  886986160860416686287626219640926441665862799794743660996574622172269009543843805626619895711080537159544452856882388371072951902591391749631535231175386014040457486091938090515865126513848216672854672944220969976868302710797696776754283801635513994348785924343481446038887129000605070789188093689165708368203569534912329761984417718980088307719432557228559706172242062794645714570968260829547941237242440720746678,
  731406031343295490548100800450125102652119910504345543338999282757748762687389687400281857925724396980505230360973273220854480990180997057707404076517692758031729421455898121525622138871157017681719500815851209224658694794281277703471274089889369318900319849937655976629326033341945940003658066247224184829184107404958692961226528068290532973377045421011893900399192737781783910311094395176664724899080736878909666,
  435409907691202045488791066249330318458808515438258341729330449170808947797850393515137983345458883651766719144045597385928187686894045401726757943416918586702904614376095356365276110680502810145170512542097898222729854899587083196587579539490083815124950970791504519910566510150740240111431874349875422357136806348577529826843862583297735635746279228670276734953079037237839775783618134874108709588773951884277916,
  839217213487570256046706051066830673423868366515024295972878188466793155352838033145356010130475232036569395688423427454932966512333705962366088018455998990634502390146650260202519108795577488265521367250975072997325919765049120059372317180694096683730298657498296723697503462673616040026628371921874434109941007581941554698241939460948626359385949527216353355750802760550812869854959116401051694532084444196533172,
  852814605354629200728244748741292328840477398203358628746108483885837018470816303471500010646609650549182352087109130975412825269217567464565743588302859995293507585445902051608735158257740096762669121918232937566522498880917709351656681448688320684543632623126218541322790986630711741238911674452710007583416749073247140825979399842820943429406880942286295266513794286919181122637373763915774165752377538998883736,
  646795567658355583692072584640295187879374000898006774780224467544530113948712818116542021390727812871837576150995005986369431541692961178496438629333263162996500412774993561700863286917809068432119577776370553517485559411798320776257157971674722111373010337654261691268573303810538518636954847626427718167417277574216555767978711706209923293194471299601884810513212802476971995024738442037174373489478946153495954,
  550333106375821472046579824536612070514325292683672877790295659986351608604727240316245088255998340724054723176890182134473630525991531889476277387311890679126967079353529185491341681731104307844607923292086193412161795762887308159847005823302311739179850199086067998868184571997480259081226803466315243086715007760618655470201153754540094880670325467263851740349194943616788394490800792408683365214984647897026243,
  1060831567424517527222469054592042506141141556200361665529417605473199824761531736487182564890048022869085875904979370395387883360849410654470258057626347351107634472609728265758506045259696720594948423520939237971851627392777279684643680437212011145527619755209991736659677839149077063580564620450741143511391800032381269061047991716208558932418391791175434045209234781546256199455003030970303357931603878861863001,
  1048165158244319873402377942446262670232449195157671898510700702698091522275409272051015278106998886145837704217452680397310514616305343825140152034102229404159145085764804243480378817568904445456826486519659850972947353515240879095675906981355105856544637592248896215190534870377432902191851430478967425977179347530799506353022552999829422032399879293005912118153464730921662917937526143287532975428064150231903450,
  1142876023173338413696822092547520981774774889802882632018142433397817297088317299017341364363742978537009003403888259305640091274809585458339735777641193225134155591655641544699536088613081113137580121638840034419774778933005228564667294691077474102582143329037581513438816940882057703331735196162873810628145509580893682890321780084900675610206645655380455593648328665114263374839192169653287787991100018056994537,
  685708802609874346941944764710593291973783690536622374285938706707294318105475451449003223789383103936189471415096540733461133577991800562801704202524487016001487668755830192573714703748773811505907529160078871995089716156185286475339335344343072552071444461949808041811544051436122233772851057943270220483377808100423019835195558888055587165315563948885630658398041422890447027751783165525839574195606125152786467,
  917576758191688231359959876223918163215470508426190461632092143854911422701794332393478155176774579745234992398498609567569717660330343447848417334698411294505254481008707929911723077659569472102671617114738167436227275168722954613707334369247905621146149617669241331897895486327612933430011687875294169764754302137275641227457270029541173857822554585124983813614707326151813992770249500620199135862889964255003271,
  918104489933706500620940120330381987576811630263005863141091118869648231400616149918482089791492668610924536641641303361928974010640346949405523334911745937080155957917925791399854027505689344028101678758029286590497425153682836165256436502880969692877304574127651177407099927830076210905516693439916000378402070422668963415109933740218274864670520002162203663866732207796692568378539277921586784495762578878345312,
  1023262372135675013283313027658505386699321369059136205730659970587220209939773341536309307496621041334923363044007965000646421939234686168104848569016445297283708404632643778817009629729828726199520984956290468945613288373251906672430188267408295209191027254827349785673141324482649950374443734549490317915715465551040244318662037652791908110088934472695288808881648135156547932675654207384710504491131428212794021,
  416591396480732846002771174642970662856370883904104249668092711706729520086052875486632497436911553058993012221952169001109928518756588732993269381824719824219596502619853588740440194352462420118934264380843635066264875812483705077689272412059514983426308146453932646214002015736286449209461187596512151813254904760511182558831342460762284735540379160573716728081443301391207465514968640895305598507063739157062305,
  437702599116357360735350146059186812486759351348295201969636087256382100596713983024149767960391600805999428261875310999469970238815660203068131549234041309315144296848628610707875778267102644044771335444286251980756031474641364976683482360243030703793108701036663427001801000695743661478798811890786224738993781739623782270068969149168820419616396819785350014687297771680541866951688613865473166154051867521087550,
  396260943238665413749947044292374926167172316252355855432013196464319330591205473173830395809849769418639373179866628957234480824634480851136847274814714184186697037138636555705761531490940507770228971631437044287277333932361768353401979391997902943348436509991974988147757239272401935842377954525345983657437078343714288119277843162494550892028436541613029266850019526814987110958298066777044515936225072182972861,
  808302803456807316024465645995289403853871804099850254836805997304720089682693742319740929027578917069335776660719641281914411936730520853833828941795636975883421142771629332676420910853739727949138538219382890763139061646853213527678647174753616065771820480110395073253429203430402525993430345044727564233073180062102848083899605675749271064584837264833875421626885540914424742538703993773112703957381023935926615,
  824270621761634102677106355489928482812612762900092132749680572384984558672133697958433080712672767058891691566877479867724528100337233901451991317830550399704758544564806599012302949510506643629852524870234024970647176818784451802361067639565786079192839490938492117457950476927558145457263913023295291028052771712726493749843525785195651708905147076866299292092191444498218272066077902900449888746507453262062225,
  550428334673655698303692124178180419944899156259735894379682347314795562029150275588510980404682605458721591014163584713684872526419744474663763340166047416285995471284877279961271386951962388259781208134000008318700690448988343298300946190612369580153211278397655696590710233538940920381349854495025342583285531472517680114663245901062909686412529526848200777154847376228974878643369948915315180110829522922485398,
  805862145406095734843059071264361839434293016721960693747951861889187745246764188468609465282113032805479372629944418599216448591224852137309257378810579467427302356214110824836155937592842719702891280845022901586267383834778688565340890640376920979965111231559113057491196651984875369685310353312536814131950804011814844347203730216965830622344680903730820188784500435028048940974425155443698605592231076335605470,
  612336792055228532905421823950314185798427174508848655712656863276961016401955587393961353758469875189566836356671765975808384284193055669433205221550306008907225749875806312105231811065830693531835501307182655566616527276734587172414940053777588916910526457066538063341966804985463198803733729344850583368725663335678616757226337441808051611122546374247549999061740593629076313499011719750569228398509765562102919,
  806572861093784139061982111221433238700836735650716161740210858308526819674986832363102026929214602540383725731273150939101434274801519784119289253215366827672553334682652395128346570808959254139638703373323034147759788227592138516545318809168262288045862812809042102025169713310607463504906388384530580267031151958790741064686481445451050863610347478962895522663871771562200432624339349211848069524399264747185714,
  925222181803986613610904538202876103366844626654973725854029906766431901206256003919216156650124284422862192444800772062456936203838260810629252212673752958812822911969079970673946888351018445334694461620519209656116986809826110358842087236151589943210711467569585204270858049115318765786505288423104041601017740328471494906022922356409371175129657880728455405211620901748917536237424952930318271039651567734207803,
  590948254306053977973721103755216093493145895726017429526345471315038894839833575165654678614356746163193629350263293817235020326953529033558144804981273559025673697322533938336540256978138164275874402321920953477035230866570362157911625565990641193296119700145835530202469919645055677225828584252834561106791134776047534215664010504397083004806111724171819985783713768438597648821472128203502773863045864967321963,
  1058704014806060112509499147701195484828378734674012043326351256956894724570092298740672815779331970461604441378986855309223994758235555146577092220824089490329225692455919623320823644831590589508936636170716245268641302461784240554081843853815443853505193867688121908847203362528737614696844929871290520783078668326115301072184406515414591119801747713593433459945020066927254417749511675565801639538721375845667273,
  834495016064443027941693417218834820368098169239350617365024725403599084720490741978245784695691377843294106132657465916968337998338832673753358834243348447524564023709938448970365140050991711011685942602033452502503418774526955221598890009064762067244138829114699472302600252963338349292166250521735690681011894051408286350972377560703725704439924597635140769796254902502645322987076696599037227268463392675085468,
  855515899084646009399893167357898470373084387801170964071465608983445030128753211432072603288124962492380095330740046403626745704600527979023868977153200573790390845250861348140467883618829471978019555352590366242012894759583761320003541621645878967609119119705248018381494890548582255854363891262601466997534120571067573383517380454417099221193164462633349764678462929506109292451968986047962467315229565226781918,
  1008083012061651400216963231164937991556637443411909314355388758540670924974327347205544754310134539462114027916198324698657988681882727751659763923732484058845156540710691031010473191009147613701453484205723503571762212230179041596684242024457052067751664334001175731365128145684667691295257732958805906670117003588986045756272451682566064274196473916211070977312624831386625207415827036969056881875495996094911628,
  634555050932731855979806203340101105690486533936904542081473935749530082493252296028290917867939993540239823405542882020413447792586260320006005740038203999784297488957078955618333002865888862796950058189421823858272532103572973675178180563058310972700730959361957944485799222846750556153922970424420209050851408063510174778439779023377347963580010821042428553506651561173350245561741502971063610552138106163731059,
  685853568960006673822339277921389034449269881654698832503441360360173877941181941521039858851028578913875565978072767015431110447734586556405214783083130221736330674000929168333519753667830499468480377923601231681703515717196945880028594794307375257991712693208692158252987252589030972224043013052367508168913467275661360106502170757309705998673552266923655623749268178157571979736215322393927835326476371871843387,
  337504682057723949668120631287546541248036940173154699338522635876220330016277260792858899572334240705891829261852993424915923381050685169056430241031429616763859533761384158508624445989221679227982542490949852478573118246849595014816558154701679293316182624124529640004860733033211633593070596939861247432716554181364824609044688843159831889012992038485855454785187644787795641420396346762868508242354477748358156,
  1068031973280462077865915411019245630030180873209979749142259897276558839493401170574469384493609099910793503041853786769343220833769780197169152733442940107290510747851918670181621755603857728734941983837792556330342660898361625768839947193906023799707211619873286762576621814865703669917207629165168248043600854217002564987729803352632384551868522843395195973133765639112632942147807668407739284905651467868938253,
  3905335121562991879043731631823966521846206927370831]

private def model_packet13 : ClippedChartReplay 128 850 29 4 where
  core := ⟨⟨(353657822029/310654100000:ℚ),(3696547985829/1553270500000:ℚ),(877/1250:ℚ),(1238738401323/5000000000000:ℚ),(1724778898959/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP10041D3200N128 (by decide) (10041/6841:ℚ) supportWords_packet13[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(827833/50000000:ℚ),(827833/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4865865899121/5000000000000:ℚ),(6193197/50000000:ℚ),(410311/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(702103/10000000:ℚ),(827833/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4865865899121/5000000000000:ℚ),(6962677/100000000:ℚ),(6193197/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(702103/10000000:ℚ),(702103/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(21264253/50000000:ℚ),(6547173/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(827833/50000000:ℚ),(702103/10000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4865865899121/5000000000000:ℚ),(6193197/50000000:ℚ),(6962677/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8753118448317/10000000000000:ℚ),(31958661/100000000:ℚ),(6547173/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583820851323/5000000000000:ℚ),(53098351/100000000:ℚ),(5625461/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(6547173/100000000:ℚ),(21264253/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(23494623/100000000:ℚ),(21264253/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1787636159513/2500000000000:ℚ),(30115237/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1454632434513/2500000000000:ℚ),(50768909/100000000:ℚ),(36101863/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1658550709513/2500000000000:ℚ),(40442073/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000001323/5000000000000:ℚ),(702103/10000000:ℚ),(1548423/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000001323/5000000000000:ℚ),(1548423/6250000:ℚ),(1548423/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7666886435671/10000000000000:ℚ),(30115237/100000000:ℚ),(30115237/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1575975273243/2500000000000:ℚ),(6598609/25000000:ℚ),(50768909/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575975273243/2500000000000:ℚ),(50768909/100000000:ℚ),(6598609/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5219758622757/10000000000000:ℚ),(45809289/100000000:ℚ),(45809289/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(21264253/50000000:ℚ),(1538959/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7986809445209/10000000000000:ℚ),(42276627/100000000:ℚ),(11555387/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8513932102629/10000000000000:ℚ),(15867087/50000000:ℚ),(11555387/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973037681193/10000000000000:ℚ),(52819079/100000000:ℚ),(9936449/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8753118448317/10000000000000:ℚ),(31958661/100000000:ℚ),(1538959/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583820851323/5000000000000:ℚ),(53098351/100000000:ℚ),(164309/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1787636159513/2500000000000:ℚ),(40442073/100000000:ℚ),(30115237/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1454632434513/2500000000000:ℚ),(36101863/100000000:ℚ),(50768909/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(130194516777/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(130194516777/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]








































































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP100609D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229959330235, 10229959330238), (10461574731028, 10461574731031), (10694832765118, 10694832765121),
  (10929720303925, 10929720303928), (11166224516010, 11166224516013), (11404332856123, 11404332856126), (11644033054809, 11644033054812),
  (11885313108533, 11885313108536), (12128161270290, 12128161270293), (12372566040672, 12372566040675), (12618516159364, 12618516159367),
  (12866000597040, 12866000597043), (13115008547638, 13115008547641), (13365529420991, 13365529420994), (13617552835792, 13617552835795),
  (13871068612873, 13871068612876), (14126066768789, 14126066768792), (14382537509672, 14382537509675), (14640471225362, 14640471225365),
  (14899858483776, 14899858483779), (15160690025527, 15160690025530), (15422956758760, 15422956758763), (15686649754200, 15686649754203),
  (15951760240410, 15951760240413), (16218279599228, 16218279599231), (16486199361396, 16486199361399), (16755511202355, 16755511202358),
  (17026206938205, 17026206938208), (17298278521823, 17298278521826), (17571718039129, 17571718039132), (17846517705483, 17846517705486),
  (18122669862235, 18122669862238), (18400166973381, 18400166973384), (18679001622361, 18679001622364), (18959166508955, 18959166508958),
  (19240654446305, 19240654446308), (19523458358033, 19523458358036), (19807571275462, 19807571275465), (20092986334937, 20092986334940),
  (20379696775233, 20379696775236), (20667695935058, 20667695935061), (20956977250631, 20956977250634), (21247534253348, 21247534253351),
  (21539360567526, 21539360567529), (21832449908215, 21832449908218), (22126796079086, 22126796079089), (22422392970382, 22422392970385),
  (22719234556944, 22719234556947), (23017314896289, 23017314896292), (23316628126750, 23316628126753), (23617168465684, 23617168465687),
  (23918930207718, 23918930207721), (24221907723064, 24221907723067), (24526095455879, 24526095455882), (24831487922670, 24831487922673),
  (25138079710753, 25138079710756), (25445865476756, 25445865476759), (25754839945164, 25754839945167), (26064997906903, 26064997906906),
  (26376334217978, 26376334217981), (26688843798131, 26688843798134), (27002521629552, 27002521629555), (27317362755621, 27317362755624),
  (27633362279682, 27633362279685)
]

private def supportGrid310SharedP100609D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP100609D32000N64[i.val]!⟩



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

private def supportWords_packet14 : Array ℕ := #[982414960062389918750625797221546706913322760237485791146484839120633409814780021839330291266640335169587529561454247461464203172183857501112186906197292445491136177228106071964499554500341725204065630533386661072135106966456755358437276515639876946047044148372059333099841906790950207382741066792411425283362277161348404536217197482655357337141652107004555425540555889536350443013836394266609831601268526640533214,
  434260207853098577597546487134069589889372194777618668868481124561151229437735954119158286075881680448649258991736988706677074948633541458151057370336788329426849350493882249708419591323022613577135895744917711314572509044325783273116135253855314976951558260763986289603509459590096539551024107852698113907089960912697446191891190344402242155875253457512580109329447162767986444285520693187767840670076248580519675,
  977040158986636104326127669171290716194948792449153219064701359863092370563053656005272545512016631732040700600552050292801827755056315049017698419155613553930929711021992650979668382528733205536724625820374506953177341939728243862283887208523328251234976916277453399795718934004028421063393161700178342383260396388493747506975965340948634620850774214718281873976861303495219977081729507632552385560565242377266047,
  1053667864341508076647971099577785213863519594202385554007848059401555443139578971301453551935643199381524993398145335006443999886471680828978941067271346891532435699178376086765581358828378452554877081839792286958803565950823295871107065563603818997644750067086916846906538243718293496089076266144544569465109130649126776315092358866211083804261670881995036430017482301144896207827751807299034689702938823264855219,
  481304750594715915988131618852168846518349813725002972111126585986768640900597273592469367618874420769330041450203139475858419838049975381536649805546275297124980417547481475607208363677739802737864086821662200824457107417593176636559486668626993026771172132785995950673945226121365335701398346240027978986157954351848276119372823002292286578961348628995410750006000882900613656015465597166521128992676894821103560,
  1038342006568011446849318788627206979984042522064704322852226790302907128004083855688526728505355240656945668065798772787060763480552468148802588106618990951412159518050142641986781720262022947934770190669319313040931639203869050995175978908668010372886436742008376955814174123582771327880429545519704799208079119999309170773158299225920817293564035510381402341261858917934987921091003801943201666208578530031670138,
  893573548591951561828332640194321776086565775595340430716434991861553729748350204856153116549687409459434197783733355538939335545013849468150983518530072845147443323205063535356484737369974338845280106688614728612222068189416877154088990341141263069158399464781604630543889954081966957526892820965605276366233403071868545419425925543163889989354184252216916486049607960901941306146414142492053533403474823824666037,
  540027165652990325564321331327384391729861258883005485810519319620659387688083718619025930451984677837351856878538378236771542832715979363178807252567637230169539262537791965923119946022773812337009086546660980785794218520434626952971996926518367470500536628394872038373237339584727088001095330848988777372114251909253093159637516550017301853134770573596313183441070816644353948701312707073019267944582695110220270,
  563203605015199872787737855871214695840994579714220674274404318945335626350884477704401020677912972444297602945231583177617804630842038879767777333519847460789433782613726321006707928334860646307281225693941628216809632015236571163696195861398487514836514611029049424414673500717121984032807187810798276763603828418478905650010473708616993730348212827256994429072520899222436385678836159996194372480912100539946356,
  791209495201404533332707523347053087672457150318944396929028101439611112153220042812882607691568519956450856612880467207470994537605805083943742152929171446302748167400617549701481189859391376406800483127824462859744998679923096109684886429294956774280376498600178615082986417071960004065642351211147883435179422970583060499292972381345495530385044770509417820682587447768289534118817536961147481492398689621765356,
  695292095106160263391967144793403855395375506494143822274886240689957512495904145293884249169853558077176778196817724669774151495736430277282208638462361419873373945818591745556871968193177764037843715955832960003031152748463450577669171444418260967306539503540268996426040528533845675254031737575914234570460782255008720487547427182261755795458127434403220874209638843026878883007809536731597296724602789849151373,
  847532730457276044100247436782698391780957484025567005447382659851420738611599493152953295495937640726295837067298080930895105579841665098003310633235508473339485153263193876224600077941399635491102442351794897495032304618527220059955269796148094240453022481699259302337989590462248620936460428191878688728030003050130219958857556647915089299489411445204194591798370598648231010344092225979435767351190963006026817,
  1043988587920758371056526125083661874793288315527087254831997107914001235207764037998106793393513559684193850789004235997314852869050787003991752564752213077718913338485253955003328742678715155722198120149572282644174186500393567578590081219006108309256839364223604281272939760358853650196411933594734018979833194833243834601607357092915619991574850033763810469242386418808702297414579657588485431618311570940606416,
  698474249321869869104305840989826628506575893719777794536216005368023838379245816182709943259381964627544901660402861156188376126071346643862031629887538184603337036933186316093226343672709213452416218563311224539168823499423975789725150773391559161179593965260693447591622137965940258842151280315466687301638122249284881629878491366034794705956766232007752352892860405780998181483439070885461278080040514242813753,
  778661494773042508021099750600690122322348268398779643846286389756283711878814114588625188790329706492838339201883850950053568586757353831058278678115152413642854508216993104994090426146914819698721111632689609961737072644697909874227873912149803588378690140759853837333154543757478864748323781184910974355896809798690994113946534862509648477018755038440560228656366617610675406088476449535588736217073219603632142,
  510023591418985297754326018231171568729082528592883297532668184634806659280118823384795094072861872543359148565068835177984744115264359598004598054066757983068784901891703830102726971789970099575793633464015227079431712241742598050438588317607703003231285649646598197882411723422965346382475713943760855529538529370540409962573880274419112163065455714080872282757519433400532068158076808475888452189167615117920176,
  690383687252239782682008318486902249642668602992490366458395509114977954363975835288032271531156602270510772780024130462956778571238928668635516241097827114157225637127172311892766908547139429657091377568410610181600407269807543740646021788670698892958270374217075554081841778796799639198409180556748678467208451196219502834289636890940373379649549297859764844914333323522458227830108806199193122639332375208163722,
  669161473354531003626647095378171924958751790889339496501004863540874436200507931782514974488461653411434061662757028493371649516519376352364786046633135802456587560258225608375987336096244808457053348912649216286802864746771439875269754228466573296894763150751241945228597843281251858758723525258851777209185097582993709349969944943689312484410182777182718263345305106111084808556067113641318577591969902703084432,
  665565463618336096632212406344452116553505577162537976364331984539139798527865633217979306616865627035043592354995694408557406760583601883818461793680079457381559459738760926727897901315847596409841125917590520454558831149708503007135870486492641768316154487182078871720865172631832585270233649195417151530079854191318914439169587724545669803512744794232268792966555370859686897643228040421399728950174145215977620,
  1182999528617690120565066795530640496996940314999197604257365095156260517406729671342459028520683011988561881298330164030271877810778612620293357129946257920819726098413192091926390266446308921954481002292228764443746184625175508147906184961298824212418414728747650339371321159307043801284023130628994268747698237450026476775001089778199503473546062295514009546422833236009411541536580543261555695541949792722064119,
  837209317358239425994097967976621651998047867980426005222391300801515394765751805416567196407843529748576164311738522489216321150943002079410089270912027404873907963827156510028984224312601955023761163026715771006032126336053941934257105656024420722818925736463800402561632502458287375257542090928184952296055224851670690928273230647990073633943463057560272581773487434364643538170768096230629670381480350838371113,
  770198412259759884106439874117001671668078581465841301075414012562181684805065125093159806350247590791190259784019083094478408464066192862241135426092731710310045142792718091823230214219991412379793684724827555969179668235320799901665511890821484976095603282579707589725742751811355302310469765582266046413057684884139260517993916610079882536259304968162924877868744283893544901212175235431470855909669905247745737,
  654934045226950050578997494089043624725108289034117744696842659514307764364886122003745985744813407741828861022240170387936003664270928087242923772022218245777608527235183898405844732134220665054989157585822957049364507956415489385384401549545715527701779422924409720177736023040432685792960735087859239777982753729307544934381676661029262894325208224590992806013860320092528740641645650914972893059338734709350365,
  662238224714604618113326708742129470573683223353499379220884014203468021002184870195109490143719363831629646125652620709810973467332278459088256078703060384132875339101088345340469647962717973643005759831307077689091440729250080688791593390545224118187171271494569676010872577714186572037748925546435565859672237000845638691930964744046481541384222295085048351047139281032588745283544158459509339240529302198377835,
  804344017047495851816699903620754874477366271657000341229243444040574461912664145435520217551449788999187392399412515007874821153279240153180548629219101713281502098175731038833064321877720027879235010122972231226566302253913763519610905554107879793830397611357501513841790431018103671526377900516079413850279246616655535641030529071019507773834710376726032056884605750848350194677241750152572655710462168900463496,
  840462504526750508695406207458828997254623793733438768215832061108525989263324407777246306577283721222700704259218347694008728033162393964613706462088839813906381844314506204832720225626142628760154622592062312705498320196747941988360919199405182608030101452874902718373588121129631531085492880326451443011212978635166922775888612275211625181091613042532332842685818493457148290388757712932942519856905912740001047,
  716301170153220655180408026762471123768172440985288455010337240773221933818339800716694014032863274056682740439304040801353247559187939810164211441752144632162504563281633716316814383707881005979792584845770503570663995246226732553419493797730588216008643377337324290487653648632386926191769928350245912274236030438094277742158729236075135359939279690027669869513291273000151877307837000640956800101903363136694392,
  1036581304996545504151039420200301996272931825884779612983395792378530713453658252379069289232621679852382403328091728878725465926482929497839488908270082768023716604547248989732029750636449665201652510426836329393281735140891806971995458669077578823389477974608983384210408007265041833401718218467776313532930583986522088397997676784733280829610141246719218735451534636001562904551830290496733688677383568586354696,
  1127423609054036184590939898833701565819755681789625369302640983655984069191651774354650519352025998925167852253089633403424346901981191839151402743278270406833886400135662294025882968853104114776434143689345124143274780837616954925275860850694966802446813157000846986721686632521021275922722342723490140453402081158249916373550530328051112647448364958951161072891543148566777028023406410114035645508860996991319077,
  1048242391449813920843729509135809070679467850760495179554547326799913862442913896741322041673782678377828242667312179791067594841107749390503881698564407319109864597032173347860820283574461025562282754373794336378249680469916414617821345762974961628699131029687973670408494501521528520744283362733115312299630361716975565316782568358758163913164091414959228708504972844659211725997882219925356523020144293707757626,
  700664677009088527019514375715256033920868002337223894414788677479796790517133614672096140936067131285395574624404691212018022594752340481944467914780192211453185830950520866743358684794019893144276163919459518134357246628506531552336966473507060785437725166978605542284594868977393129515311261272252821489523007085424662144021990447605516595013137416390706280623244359826285409917943738039481072047369317204302732,
  865441326441455726884198335942711066038289682192947539612191338015050436767125657753525316801888102176437196930181537293500159347567689491016958675893868286191165297116226873840975210103884078281757651557284147920499151308371923299301604225410305396607536340726040247987217182762213923488107934625876774639270069706501001856002852367500241792013305810664369389467685258691288798300078007164979127410099012098582940,
  936838449501683648722776201409814189126946850693604735904024490684106295470833226410135133053642105657932195628859622665525118091118402714203737742289749206317404179358096134199077663127483134845240419419675638034752701074278155934292731288761553977657312230448830409078631568585592553133265778420097684285440645609504922760078218375064304636278373078110608262084547059665340606513642186387587840067220578061296454,
  891057015860856420929598095189423514960466673639544785237243171304756016929571920075250467584063012333755122917259514991029749259508576145567428618106140901090145381653817293925876239765328172842446767675472246103694199296862895895110393664899205509045534601694115564027572244173281213439643641205817486915637031266953239453776929316153424266879728020151546576451501682290898929183543669402789615740588605813698678,
  954658582632223153414849399845730087675555620634154095699155460173279867850071661952679837096910684854528081958713036642036653492764252926643488027789728103268724482354135749734467547916582117262754015619852883732544610141369631084184850945283028803505053861688707659152041409380620796544434014677550027442668792804060733937954479330211383127735308121343122981460022337791997897065993998536148706824840885487525087,
  428818127655057501063930447569778200224540046144491271132542320258110257904468176032592747399409982298898846063599514350581234726132717636283786441830132232203705617739367891720125040475766161176510166365505358359830389692210466788466330446740859418412793307576856926916990194423889122129764785287711048491584595681116189390871039116948736359349724177218654576782652084779908440624568341283484390193054073354309716,
  1105024091427852873521991156553197963083611185506485435209845444813677527811003755853087760210333545553267387669157319438021635016180168502745858832142951696580192033581447355249351225802687694880153302153500821981690812430386322441776576279122660915986975851130579709315477802154639381358297027499718702772175127823300776714680180592513916839399227512321816912611239840179512046491022756088089052971463821161509589,
  697187353004872015063060701138035245230212364334091555669866042428889577771349789206665788132212903323379838919517256188032396553957277395158743933993593186856971195091044009680440941357026402135763615919431411396594606745526955037770074799835655752747951062057112087033201562774226176841663190707889775727972824162107199462420375606324030055680798084622124508751639480194386902408336638113545733592246460674769465,
  369908659668740231275621666488367185551843877251829957247696154898887815324482688122382424521562803844792457705368864667014525199333589107153415911737906475415611567481436621708321615190625105013884799358315015136860519838639202072601811573122932725997701604613405898450236635026189142581853074143921661063113590507690855122184230629073578955740654316463849842565261215260562417064436224949440403147215353077211973,
  682363900765184242755339150808719479391412496784096148806092946931850174681296910183064240667408108317415821081167694235551324387445525251068487962732458979841927787669680475102664477995481340521984857558637241044727754289207815532560379842104521549014278872553701014244543390203320050570689644230183519117323858048815825344800388123700723424722153336064462585399826196928068564891203268294223530064219561486922476,
  821978692544601916082370712154058426316142897529484108600231385314632909006662473714823951360076191724498178056040814985367771320149324637227819535446330271545554472599380609653999006373450638703092401665807728004437539374134703140653198671506555019401368526575322291752153649239783621952746257268514226739796803150373521800823843299057949792026426322389286437194977204352239914214179478210714980706148693894680069,
  547795070505399761324238854550106172835509020562269879766756957068993211435684906306041125079151117071746512281675058475412144637964933473911215632706921457094897929077869805936817181744314663746437026181400594113827920400030028597866236585722476045592898626251404865868228650848289916084880321897587906539944239605737964116568265267518084522840749488467127338725726388960817170280436491108474387192238385119878640,
  1092820995249281563765258037148947691179524498780121692631265751405036291617568489156618662263030574668326804602292319590822560355489699529187155578932327050402353339805390320381037667300667530437150884327471267352664967885375657202398101925529666652669831697920598323456147533522675701665292847824482113245849841277844428596072863863576570473819598450567289406201097855683681697621433309740837354991155277997487150,
  794714730780794839004370455504490599109703887052372267953159668321354577401734668304158051117267726793457174518251445112486189556072493052234497961844005903798675782178090203212903600224855712366858186880818688265110844532925399873711597075702437447031867871348382827278437180516406163699725222913082871612373498745505225349481830159883036825221670820593068078305071999249300911895212242869235798451801487544366801,
  1121101582981706529158033402425247994019898972404246479004011289704718723983445941587347638612753911553771401772603195835882296409762749162643805270015847312403384692039537668744341630429619080785247797043605369182837510058605719109909239728615126663021115089204996477728145837309415637040719278233775992541258327696819527966236902525717285719692655421346959099916944360617842685069394596445212065029858712674622973,
  613823747609289654550205188980407519777972895467577447643511838617635942566045772170643780736657287580225121859296111616688937975208860224794334744822308055812627623303455491075397289548021888484801834899702244756613623679126490559886054356298614726232019063083027609579509822945481084288862922726043132607607687372591374476782950423967207343870577637319193670262075348793234516045942210180021918395913929804482438,
  538090315467251285633657909832267257441412069188804087701112348394308905274074527611513224520576756066263685138810816734591677679194457454585997116834120068235552544842241286233803841555442960779530999894314805977520366861702257229944653015389242130633495401912082783579452804797548695976229576767877694950365939932008909309455949864906697889527560066982163220636123802635760528377518190472458117143487180435064915,
  467250024208042359122725016806963706960335711243439248345946512241684148848394285310925040748686898614345272332192834465646228879709488304600744746310381549031478487406087540583023170138195701970917397995121101667268251615746270721852636562995168509446373132325114232029826803882509498870964524849553329872026940295357996711673099255674377528436318991423016149663503917619257382056567217004713186404183462857280551,
  414782501933842415526286064024359432703415030657870746137673000076784379997529364469555812062392419339440103059023446330252214300955872451573190952212435256243916971390290685960740112163495039663927505471122366761364733601802105377086466131203324137326416393183668194016425880012529974924247192234395152939740252392075972411955141974006650966611464563127104189516648035849115021991817229693118714481201430254713072,
  840664044175567716557768096445948538144483653419099039757194906742995899907848940439867202505417379107505154549272898873810835425183802202318600177244952119872947304365346726069983182059009945278869417732378996164685585997724099977683467222326868620453007756794493849605253333709834160057170949830789993542607454310922055421153809890029554032771736661614817550156675286229274023256516152717118632223969520527126067,
  526686761928160551799231740756156068234801087449559483288910813151292357730729494844535055340103351749974642339978505309101929416552175424188173344804484269496023575372677714224473702288109899857683563694222436717757976407953703309307519378820994386774913334451831746303882892440690237219286342340702899129129269950057432881241986427576589188988871846509503621397056352069397364887344429596534625737701841875954440,
  709672448517408847741904904367782624728611915418249518075319874633013293704552922739401634174155059062492273945115456907062096701541159959055893229104453748602279396652832600048805950949870898374190823918728515429993879804865779821900050864913816226409136932770688384706588657911149393218389633599349804017791211073766030576648757445545825424663883864745800985726679876719691745612769705182230247502866373891707067,
  584537482101750380814358599056503888635531779175348782338532140180663887931457674039655067627570031823938957259992746470183256547580286275754323676789138972153488728832019006820223179667005780836655361056465571565561945877069870345898525766153428085747303878236816153472188905171374839340662526599117555689243627899575498131236566002635003007355680761896297180114889880217470683512200929194337806855491087660103056,
  774791971426734794193750107584739564437997820543394205526275127917321701647682096977950022021558814047231559537059392678341889865107146077683476055161248186725169420584018309544840092466175636352191128830422532512915237012916571614823484827433361161346033996539800084813314430467913620603528183754146953941162290056218133394814045027917798874961977290292401248287001291755627428607260480224026064295723829400414057,
  13996724577813717068289660197197083229153763980102167522829258972303052401054431554314700258477725448346369317795571782997956414576008342694845376937003076562400171069119611213806754832610942439009854963822788280740981166587166001117200154595395546000338899491632633192630751867381016745510399979924379108146065705597149474582625562614115339568665721539595043667785713657195989008862174061]

private def model_packet14 : ClippedChartReplay 64 879 30 4 where
  core := ⟨⟨(11833673133/10375700000:ℚ),(123167465733/51878500000:ℚ),(877/1250:ℚ),(1236002265349/5000000000000:ℚ),(215047520363/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100609D32000N64 (by decide) (100609/68609:ℚ) supportWords_packet14[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(200000000123/200000000000:ℚ),(327651/20000000:ℚ),(327651/20000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(194660447123/200000000000:ℚ),(12317361/100000000:ℚ),(1624093/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(200000000123/200000000000:ℚ),(436113/6250000:ℚ),(327651/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1216627794579/1250000000000:ℚ),(6920241/100000000:ℚ),(12317361/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000005391/10000000000000:ℚ),(436113/6250000:ℚ),(436113/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(42462283/100000000:ℚ),(6508211/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(200000000123/200000000000:ℚ),(327651/20000000:ℚ),(436113/6250000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1216627794579/1250000000000:ℚ),(12317361/100000000:ℚ),(6920241/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8755114964043/10000000000000:ℚ),(31875509/100000000:ℚ),(6508211/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7167098954799/10000000000000:ℚ),(1657783/3125000:ℚ),(698917/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(6508211/100000000:ℚ),(42462283/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8225776255391/10000000000000:ℚ),(23446683/100000000:ℚ),(42462283/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152955282707/10000000000000:ℚ),(187761/625000:ℚ),(20192577/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5818290103449/10000000000000:ℚ),(50728549/100000000:ℚ),(18024137/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6635785582707/10000000000000:ℚ),(20192577/50000000:ℚ),(20192577/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000015349/5000000000000:ℚ),(4944009/20000000:ℚ),(436113/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000015349/5000000000000:ℚ),(436113/6250000:ℚ),(4944009/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000015349/5000000000000:ℚ),(4944009/20000000:ℚ),(4944009/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7670124964043/10000000000000:ℚ),(187761/625000:ℚ),(187761/625000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6304362786729/10000000000000:ℚ),(1316341/5000000:ℚ),(50728549/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6304362786729/10000000000000:ℚ),(50728549/100000000:ℚ),(1316341/5000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5218056111729/10000000000000:ℚ),(45769729/100000000:ℚ),(45769729/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1028222032079/1250000000000:ℚ),(42462283/100000000:ℚ),(1523121/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7989003614043/10000000000000:ℚ),(21106323/50000000:ℚ),(11493301/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8516975917791/10000000000000:ℚ),(79133/250000:ℚ),(11493301/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973345054799/10000000000000:ℚ),(13193023/25000000:ℚ),(494093/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(875511496333/1000000000000:ℚ),(31875509/100000000:ℚ),(1523121/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7167098942791/10000000000000:ℚ),(1657783/3125000:ℚ),(325203/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7152955282707/10000000000000:ℚ),(20192577/50000000:ℚ),(187761/625000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5818290103449/10000000000000:ℚ),(18024137/50000000:ℚ),(50728549/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(64538465889/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(64538465889/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]
































































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP12601D4000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114665625749, 10114665625752), (10229745385610, 10229745385613), (10345237572372, 10345237572375),
  (10461140498868, 10461140498871), (10577452497581, 10577452497584), (10694171920277, 10694171920280), (10811297137633, 10811297137636),
  (10928826538883, 10928826538886), (11046758531475, 11046758531478), (11165091540729, 11165091540732), (11283824009510, 11283824009513),
  (11402954397907, 11402954397910), (11522481182922, 11522481182925), (11642402858162, 11642402858165), (11762717933547, 11762717933550),
  (11883424935017, 11883424935020), (12004522404250, 12004522404253), (12126008898385, 12126008898388), (12247882989757, 12247882989760),
  (12370143265632, 12370143265635), (12492788327951, 12492788327954), (12615816793079, 12615816793082), (12739227291563, 12739227291566),
  (12863018467892, 12863018467895), (12987188980266, 12987188980269), (13111737500365, 13111737500368), (13236662713130, 13236662713133),
  (13361963316545, 13361963316548), (13487638021423, 13487638021426), (13613685551201, 13613685551204), (13740104641737, 13740104641740),
  (13866894041108, 13866894041111), (13994052509421, 13994052509424), (14121578818621, 14121578818624), (14249471752306, 14249471752309),
  (14377730105543, 14377730105546), (14506352684696, 14506352684699), (14635338307246, 14635338307249), (14764685801626, 14764685801629),
  (14894394007050, 14894394007053), (15024461773354, 15024461773357), (15154887960836, 15154887960839), (15285671440096, 15285671440099),
  (15416811091888, 15416811091891), (15548305806967, 15548305806970), (15680154485943, 15680154485946), (15812356039138, 15812356039141),
  (15944909386444, 15944909386447), (16077813457186, 16077813457189), (16211067189985, 16211067189988), (16344669532628, 16344669532631),
  (16478619441937, 16478619441940), (16612915883639, 16612915883642), (16747557832247, 16747557832250), (16882544270930, 16882544270933),
  (17017874191399, 17017874191402), (17153546593787, 17153546593790), (17289560486533, 17289560486536), (17425914886268, 17425914886271),
  (17562608817708, 17562608817711), (17699641313537, 17699641313540), (17837011414310, 17837011414313), (17974718168339, 17974718168342),
  (18112760631594, 18112760631597), (18251137867602, 18251137867605), (18389848947347, 18389848947350), (18528892949172, 18528892949175),
  (18668268958684, 18668268958687), (18807976068659, 18807976068662), (18948013378949, 18948013378952), (19088379996395, 19088379996398),
  (19229075034734, 19229075034737), (19370097614512, 19370097614515), (19511446863000, 19511446863003), (19653121914108, 19653121914111),
  (19795121908303, 19795121908306), (19937445992524, 19937445992527), (20080093320109, 20080093320112), (20223063050709, 20223063050712),
  (20366354350212, 20366354350215), (20509966390673, 20509966390676), (20653898350230, 20653898350233), (20798149413036, 20798149413039),
  (20942718769188, 20942718769191), (21087605614650, 21087605614653), (21232809151189, 21232809151192), (21378328586302, 21378328586305),
  (21524163133151, 21524163133154), (21670312010496, 21670312010499), (21816774442627, 21816774442630), (21963549659305, 21963549659308),
  (22110636895692, 22110636895695), (22258035392293, 22258035392296), (22405744394895, 22405744394898), (22553763154503, 22553763154506),
  (22702090927285, 22702090927288), (22850726974511, 22850726974514), (22999670562493, 22999670562496), (23148920962536, 23148920962539),
  (23298477450873, 23298477450876), (23448339308618, 23448339308621), (23598505821706, 23598505821709), (23748976280844, 23748976280847),
  (23899749981455, 23899749981458), (24050826223630, 24050826223633), (24202204312075, 24202204312078), (24353883556061, 24353883556064),
  (24505863269375, 24505863269378), (24658142770273, 24658142770276), (24810721381429, 24810721381432), (24963598429890, 24963598429893),
  (25116773247029, 25116773247032), (25270245168501, 25270245168504), (25424013534195, 25424013534198), (25578077688191, 25578077688194),
  (25732436978715, 25732436978718), (25887090758101, 25887090758104), (26042038382740, 26042038382743), (26197279213046, 26197279213049),
  (26352812613409, 26352812613412), (26508637952158, 26508637952161), (26664754601520, 26664754601523), (26821161937578, 26821161937581),
  (26977859340237, 26977859340240), (27134846193180, 27134846193183), (27292121883833, 27292121883836), (27449685803328, 27449685803331),
  (27607537346465, 27607537346468)
]

private def supportGrid310SharedP12601D4000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP12601D4000N128[i.val]!⟩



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

private def supportWords_packet15 : Array ℕ := #[437640202776955807349109403440235649140564699672733537458454292041176663615511183861661870043233989145013955568372687487743881765924373030171238249594221179300452205654148061722416942694645857248659723227704695723931902349826376868613627348065872160142100580877079229807981522214928829798474023311378016288550312100505632621138384886716774365319159208456192734081951886553050957906681095607234055442403249192468848,
  340336936443627757586682851456927369274144545636918805179332378640760534918750266443957656174553969548950561346112767871609872401878428734716366641074579704133149641053014629514438287215402757160414005013948439624656435806474105019826274568864565771617375321786520319425593232831714077241862296062273266127077042859602349912031026042902510585247631771293836388853708420507564716857282980801072987349147892128948116,
  891243005264014267008799152754801900254056535665594417314314504590957288367292207135485322307197645285597436169564773026727787584368038602254162942535214646255259565517465443170285286000475542152809394864283954949317616085298496749092866313251797560911419063522619610304934177302136522689062207311961392893760909759443854039473489951772841871238261409037410012858482750094373539445605250591710158181988695281602920,
  462291205812900872298818770433702665956215687116748779781282381556269612044313164807429052648970228007411444889468063382198582233486634041118998908100758921369713442351519834185980146385622654673422828038417576066365540318649429833091182392915601165679464409227108594762195764650336718046948283426857254294177667247438790479364100986438686685539692244071056254764857339897646214632561082141372941881026336601705444,
  371406557491040135774701793510851954605763611680666285767723169346709530179128060974894964724761287610434638869383747982238195326004169811409019229326215101108664138520019023763409409389862377915717186273542389393059698483437727713069808397819877137910536188355665996973377928261563397532700801030609420355185024798558886414097755983643143395788836036809074994782031871990574328946364443745654884602037346423787154,
  524135171960403843392773520002615631623160764479473958448908739129555210804813591543745394281634863305298779847399687156418827551851204323628272347320125129268406764336900910110736254204448589997269646501171898922418807710311697364025616235823225416753857477204030278426241106746263123494782478434557944624976049949428627321466159033916260223327841950542706376541672152231982295526694367093048348140829930812637164,
  494765363401718079046227681384387346615810963538545893806402409278858637343235456191083509216703804284403305840398884585138051497806560521539639545131458612158313509968182640827335596885520327940935106855594867719933734853929586039835003186541301816536275017316220274899839815999262976039378249858509821343983624269987007762643411642273271731203370757298942203787017689096000033550121189386283373973318132917796086,
  566843603405749166731251736652219856830683953754664711987632705212380906828181322069794102847660412732518853978567980336826828974145334261513586258414526013377962245938639949547295525432102211710998918472550899329724935640973967159356166777565806663056815345764095296780225374397727102228876114629697691510966515529178181140109062781366787656734409536825107046886573051464371526313913006763521071715599714417651261,
  1136780313869795123486766128644490645436101087203192394934720299094925096161005262320504561030261872333506581061096788987587828496827530493348376218048066177301547221870693486832010227859248733618982800233679369660439798320606095975964706309842519638454181588180171891589118027211594734203044810715272284776076991598337464281059838856473623525121443577036819639756151920976698501124304255153058991388641861051399838,
  911408063216948102378690462227936723165418804931707547824846911432168316397491799382675404929006723192374443072116178296050356100116442475732968558471920550150567803305454372214862335175031622464965965386556852529795533050309258005863115853429204385634201857606229588042894533631143692422800420158042515773329970919396009869154583592240378449889358365806224686340705275646424285126360401480738418144984574395369083,
  870896990260549108134323269775286202886783463698456560060961065234469095200047486467750757874772634700267072436751828112207484580388518962492517139801127469323682054627290652488675753510261578567205364446920004120085827038784543766393359384631270901770498046111481402393552505643207484978152383314109276783566249904656762545393859447853021373358789873342285922446286053608480955922305989463998074007839646110345100,
  809445837459239687429932337364533257184275830432225900990087896805894742618196082320274596006456168074301055006808942181771053453596520531675191355230071568536507522854676784965637058837287249060241721396714092077353172585674193922686088871254253586112210547392643423052379927723342511886438465425244150937758936644014845801636370294726948614902072761099968203914908376454912325805573967230690668985623660607537850,
  705354559587075620480789507271953743880559807683471308159254340866114020614955680285217956256108227636579489160147104766305244325737527101387152721410179901124720560785818253104862227678916125913860456790263290073697014248901825957393556600768924112189676801350433890812953119092768620121123196454458342731858583781687101089342619904647584990477887305990345740749166646862480115940123990348136974582047576603454996,
  1069742174113556527086481892420340466525314063440683440925007074483825770404665237497170528213698071446851576450917857482105782116875767669298193505158062117306006272549335950441663935492618312496637307438486117721491811958740276457299354243819082615730394149230648235544154522423599745659902093791241790449188446583917239156571303465631253230729013053563164391919982920692569639414094665796329597827584804266069738,
  464589960367728585132182672953052072851814456642719936259467486101797647791793994822311845387215778196311090856017286532655937243588089187481291198014615241893306464234118692588417976496704014126236224433402356428397626486272479195377394142928718831681200565994217015597162581701814453534262137010811587758991012480346190067743941651075088268763616778172801659115950224000856382227116355883226745220269308810588299,
  514331644243179193846308153938323314655032831186361195099381434626461154336845162228696031891121435010912570778580180211512252638544251013909308204459065372018991499630809380979903058686067767914538416115327222630599625899049275588091583577498069455610659198391009188489776483459309350329571665280608099112487155431448930058689453115338667651568223658940351921072289567734553586474907842772314457259405805654323975,
  1048515593089023696250813060254279999500949775333896161779382565880949545755016658456550143290792439943178633848101626680768816127051094721234198528536011778616289428772995514549151164207506963450696809327366315604783315164671162735253176779337867834696044009012413843422830475436139925392470007594290393309175573530837162885857965765199960383345988671318819878003867828609423389066107970012959596466247674226545358,
  1021556669034254251399961579608364566924945290596983546474395471672464260852817115888666421482172810426451559599003049563292957434865988450307095684541596091640656322241981866466826811812296887170945049388307232668222439191154174196734630151526880896389768393181304106546070898461364033461257928312063057236053797532982599745646249200921734358908755223664268052317448045997849051577980189314930502162537266574583794,
  896207567851357339198229896648004744880573765593200363410175590814823074431150270664942754954763194270892791335268544176712108461259408103693847867516207833423072345064425049596922165053643986736012615217043498372239464894974693880411384227529490599670096577629658081878191291187551364073775556803800723553388582235001590449560773111080761153388480921865339731783626836007547036383226606262233391375752017443654344,
  608550362660833661056228364748264250234159996360678369368195046419546159036214368230163685259934840610164059846720604548701622263396001139564001806810510595525701637109092285019705852701682357540885672503061514187429278573979611413374580708936823742930338393267760170342791576213065694259128147383723123658503969999446929037653489190377860126688278720954337066441741132047334917162444576785382582134034998073180248,
  889424342275822154335501791401291689580084698727041583923102358672430416781346849047106435452007374452631880470301890273562003830391679817048864092339578373026371065337351782016899897276869012698297155622414153568240416521139345075547547831459512372302065616084882742747767981881938825676356301898204290935948210681713845149128247088782041554466712562245848256305208986061603746501026025778486110880629802070604219,
  701027865887429262143357360604677653990198424331796072784131299080134476615196046391658590735476309337434865273229117427650121827053840965510997821999349086631894869887995818137391937587930298526354817805455972395802181750729617621787042020719622526996302623563691309528726837121896638558973154968467557312918624328718234098681779255854519709100524694141155304727473461766487071055940592832378195085400290731944919,
  434369197946244629234910724741139586480246080807074023414467994588091847913670155765252794658706198643812268810454618553504239296033892372538446680588913226287506422458437601428505250860310699058524366103783245766191858350741638792652476745996987303611038970284353633188803588875809369354398484972049029338249661275917042110745658739459822786334222517933812473980170992370673104697164427477381595919977204008511991,
  1175244010132322754416175058351163341575792124310952647392889752818570446650847026931565052326986313240426410117923938117060584248481179278188059724005579825027708399515730725784720063684848178492778811004271872677938439051400178363949653791328593248721718891155470930656883409378085882724433660518871188609076783486037740419532764444806278298550441140843174675782060825691992072554366131095453785067271014922688038,
  418187090641190744851430037161961901977298767053065632997974282285612223422887208218219775441217830452956368513622605618446452388424952037685295871540131823571603717814149348258820700601987213425734975864315816002569635264557212685419273091773527342179217220292023247466381149974475726916569903748092290564247085010897302104319211466864207636048308679083746216630121057106918302151396612873696928675998782717120751,
  975024387114712802607090607333479341518154387264503937658084963771117719284929809665592131532305529126659738113110240347842884530801947379695503879830284739611136182986061728893154574969184113596499520764685305640347107871841130436986754327071183923687907275021386427985039066062763814056633020900738697177380484813458666865899204069358824559624954719736123845498481691627947317629812266605602891680312253917231642,
  1042690548080784989624797596884654200742026369329907116939516545669362271846062346906217417945656477827096039877779976566140888653754167006057528758646070931124971737238455506679678623643315178559872161374645380591070643815829327130620303311663316354245357866749986850767107740325492518413622165139214398673111529257992586797549607198111407270573650126870690224073293165575780227823117567707627664963408429527838487,
  962309497631223167348695464949955712909657628284718947225565136327746080958493989894208856786411610292655801109827851375286458544890179806499773641082898421351439465214713986520483091177086415190334789004301558304903104761541589605244421869679629612963749638241406730579982629597933296400577270830641639608570581260370147559338409720070940587617944063908090359621481951890959560900514633232947586610894265644307092,
  575489838252407763100454072982545299905835802210503487090346121926669991988149155653432405454759227096670635210666058295471916539822652634273750449553762686324521293704964804921406585084891181437976209857069598604509901651534260385449337224247684953334948982760479381896972740610599433915335339431906004150800892501446883642273437529949216854112124616110221689406398623875840230690553715547945455647407233371928533,
  1049595406866040962107836655071163890847369942325898271645182986064303004682773615144808148115530830484302553346925110852977351982219288338040359370148334492969744213243835000986190175342176788551901882354712721678050180390210480855905167032696365568244886757785725174931133301637569900374544259952065847404058024477877444548551665733110683936345807874047033137508907132745906132259454121399673005403581356591094034,
  490753667738613485482980351212393989253060650208022166565512307102432852195621730442152719388239600088571768092791935815720518941255855003311332924249330597634449187946052080397596700733113834834974478706199979516120142652065114973322939510710981200969849448731551461557054389569842695627280611446761894121316680200830813593679958562157129793508019914921709580786538795961131103211934960246215341529850925411379823,
  738800554674391736963302506477876061002646393146771027400619197350460767991154757374087280996759709050522311969589624686589626950638079121385965861728763463529838562394258958606467861841894044839159971696450655797215400220117873746150025501057682573653509258294961215034900354187286377863259700200301555489272613866747674294312615201221237078205977280658389387017407309393423550527100508705852400994178205043020998,
  1023705994500933452851934344141821710309661657120605575369484481459473739655031641531096038079990956799972201759154175031751822273113303238280982451243847568214056453878753390505315040383626135759912994743280721512649502775629381404904030438243095357427568389044858761115746523446604378593862454454172026267996199132881659509402759259267655119718760658025252759860249489478178477068100859659475733442522688359763058,
  1089252564915334202964042665901347008219208057258199312197264013949774311311303706692421529306326704702832559466003606379438320661046286856276181309361327622529860903981773984151498435835346937260633418219206419848117623804636789877944688756635463334925795104901651397198729920109001061154540140298324438741271527802667509258915795138684411291457893556398470774645408672647637769562555620299204296216451333361049481,
  1047333840164480207596704448044512370949468600424743493098701004434678262832440128615970446038881623327820000852748182900115121904591413454105556224833840044861691486919116561624591317045088325554292523693103077257376332615749138728879159771868552852580419755011460827658619239099799633343528621547816087238289420326174122425941849618559744713102647043496354327765269749447449431449555799666427461771365689286853694,
  619832435466106423402367517439840586993139022261056638083475177361260730945174560741845591963927248908063254152609174666297653699919222005220722929171003972711719643809073262072374274318501199422507673592625706398940754076268283096497135262061956261848236174499901387021676940791741338366745595858834949503136387568573240272870891355936477756105418017596596455749134783559648264933933155160447394879995463658119939,
  1047208980836985806030720514380148250913864358143727043237540974365198878708854016332332372452283002983323993471369202823289204767343521958768383679436565627901797166952752763534539346337893576165045260822788004580962680997986610759496726207856360271960887616090453493212582737208855447135137842291587592969342644483813254286313676976541799952299888058583118565705753871788418290924846128368723545212124359007663164,
  822947133244045243944106232647990431394226546612264700361686955782038053073554814104036821112038542816322527170264477111779481166241303315930227231533750426082040624082921276897628991142176280861371676231871558084388723568670990850889771148564724087719899234248652948148140928889493546616890194200700673528393873179829161961947836664876632538955071544733471711226699476266654540935879810832919106084271901305344660,
  1027376884261800413577182043031397471599733959044910443522442652629994959874895618042142427711717491237948118153131887555119332767153955110924946928627310842303175105914152239409337678112150975456222834412776365424922417654787799272858420838641437808637121181593034115140462883702300945085310870312520305512851431716156504229860697787882287834572272836819956709560152785912909782199181333589761470932093841325281956,
  1081959192291230410154567900868202092605332994345394461174616858774209352806994022366673129522826688315117365516581644080324789895048563057145650173385342331967937822441449639865179809163475909536675391359772286174642347998205851905736523189040629147764023691371639453873967513257664988615040995815300586900308447089219471014911726905169996292499549872044984452701116471093288010331078168603288611081611634472351292,
  800481950903904550013622386622951692861702992397184717278317968954197574052922516637174259639671025915877925198884235003378038383073998717982818489783672529545487659216378772925415200825694498816824660150903337125606656233459200267382438303801562704214111549961331126410934778479132559151769086976765003593359072580033448029738140379820790843925191761724986714727259975807553278608221148496687303233166225073363457,
  1035021532460230653815502822900478012475292095573366513467657997045332322271992130271290980324940045890075563633760668614580928213848470337554922424647875928866486405200517237798972291897163550564945739663220869935586477997717065337470833531736036418009237924140206737537448343541805340756282495442372594991402441647221286207368535602105757377612357987229541476995361780482310729991709231662111741768157355184011563,
  969455174087079751082347883403224200386020073893561869264714313638844606029349681619566628497005606636022856857282188212734849953781692002651239315402884990156955247485329613267061322617639428599740175295695630570575610526630453970097864530190861631834872001604334060266705203852401606812968879075843243662497545909993863054839629975834841116091550764149311740462449011973830507612125208114574938110192161772482789,
  837235594132064061458603219913675881655662103619516209169521362819464195962205206889371583426476793477750286070851539858863646114188803100074252232905431897739273155403107288562779794087998814925616674604474785968829238379120397303322393544502216030149131201776549536246202854620828028173909169906332343177466410723807755637301164755940423509215495192284698218125191190630726697944585410684975712938724896959279559,
  1060878721058856277392488392158452042380796133806520338236891700513984107258199745840900041820688034748540218256569391982598387820285045644377066874201979484469518294191408375240309815046900378112153920550391690002809675523162557641776050589554102222206653937654538820986851432942696973617258332128698869307953980675567288314257273682738890395822783901109919290390161961355493844615594415741569077505320761033595196,
  834671286635029911067745237732612912064243883043464437070113576530475495292316440999138330995529035950132983286282041000095172824105398720535901287725437935272226810538252855347217236848438516817289495488488327525488612446882996200416994998078199836957513607293328595181255878354937759510314754839521325172280612012694526966068633205049506705943689358615139706182694584224937634503447511369709790456719285060624823,
  764545915173189433939144498912884024975977613451945009651945212121025872637547910219413284239602254501503623234741031194806561685482929662505130514990960085521102028648775855682493464032047559368364590283165991376512631592217049329422675479009466132553879878247026700301625515418322184971919430424418001020263782476288318824636497554196053647957993488050775492750188500282966466266312689985406195903934684368862592,
  1083065738654040891878137451601323050382356929211647756735122956700791847017508202904489976327445518984983799801370810732501326318674597931313181961836101495787780674309012579130603618392087386063562370224078917074884845034593185165686931029247161986579931386447032246012249923842803943117645657365282875321920995462539538950087168727608112414866609739256175432569422203140010831987082879276466282026733525004933065,
  1051668428090540138270385669765782834025044452647340296079189118405866378308560238766956204093348997039296375247462556783922003444238422869565394581492151225382394771180227280113787043862100834467275512553504133231090788007716818843660425409291731876132222447112333029489209955603829795971494286191091283442608006148041127708770906954157112315734192670317890503753111487379091826571609489707892502737681918481043447,
  365424361100849140065351554834281446132741109338903471464712759630239036603910917780882776064737452891741975117290093149973402229953340681529410869192894521211035523323446836271468031545555945945441572386157073619510359698479239548093398240883292833013798297382943753854927024962371116267450098822244663429983831506683897550649469009358246350574663262273157758900402037697579467328060205286323203960426332131062818,
  396723027502338119682535317647130330643530036378788404513778557769549122853072710714517780329574229901673698749117621299274495905311870048795426371927603698282147713887830037239251660551443973084330112131477304156038638528213960235503163014588078256635671061044667182636260471505740645330562176991094205918546673795975772243693800792345477995585230220113382107624473202230820480885585278430297049324126678561231345,
  23551626477200570866382767221746435076247975928330554336284480525004101291769449320647700750338061503141]

private def model_packet15 : ClippedChartReplay 128 820 28 4 where
  core := ⟨⟨(356362565951/311887900000:ℚ),(3693499958151/1559439500000:ℚ),(877/1250:ℚ),(1233278146161/5000000000000:ℚ),(1716003262087/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP12601D4000N128 (by decide) (12601/8601:ℚ) supportWords_packet15[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000123/2500000000000:ℚ),(810517/50000000:ℚ),(810517/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(608394238249/625000000000:ℚ),(6124361/50000000:ℚ),(803563/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(3467439/50000000:ℚ),(810517/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(608394238249/625000000000:ℚ),(6878087/100000000:ℚ),(6124361/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(3467439/50000000:ℚ),(3467439/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(5299531/12500000:ℚ),(50543/781250:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(810517/50000000:ℚ),(3467439/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(608394238249/625000000000:ℚ),(6124361/50000000:ℚ),(6878087/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8757113833521/10000000000000:ℚ),(15896301/50000000:ℚ),(50543/781250:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(895820875177/1250000000000:ℚ),(52999893/100000000:ℚ),(2778723/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(50543/781250:ℚ),(5299531/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(514183219499/625000000000:ℚ),(5849737/25000000:ℚ),(5299531/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7155375290813/10000000000000:ℚ),(14984243/50000000:ℚ),(40328391/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727258187677/1250000000000:ℚ),(50688297/100000000:ℚ),(3599487/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6637380040813/10000000000000:ℚ),(40328391/100000000:ℚ),(40328391/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(3467439/50000000:ℚ),(24665563/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7673370533521/10000000000000:ℚ),(14984243/50000000:ℚ),(14984243/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(788104693927/1250000000000:ℚ),(26259429/100000000:ℚ),(50688297/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(788104693927/1250000000000:ℚ),(50688297/100000000:ℚ),(26259429/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1304092626111/2500000000000:ℚ),(4573031/10000000:ℚ),(4573031/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1028366440117/1250000000000:ℚ),(5299531/12500000:ℚ),(1507451/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(31215623031/39062500000:ℚ),(8429767/20000000:ℚ),(5715779/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1094639227617/1250000000000:ℚ),(15896301/50000000:ℚ),(1507451/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583283496161/5000000000000:ℚ),(52999893/100000000:ℚ),(12873/1000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(33281323031/39062500000:ℚ),(31572451/100000000:ℚ),(5715779/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(871707531427/1250000000000:ℚ),(52725219/100000000:ℚ),(1228449/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7155375290813/10000000000000:ℚ),(40328391/100000000:ℚ),(14984243/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727258187677/1250000000000:ℚ),(3599487/10000000:ℚ),(50688297/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(127968940089/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(127968940089/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]































































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP101007D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229532679352, 10229532679355), (10460708789023, 10460708789026), (10693514927361, 10693514927364),
  (10927938001114, 10927938001117), (11163965213882, 11163965213885), (11401584055169, 11401584055172), (11640782289986, 11640782289989),
  (11881547948977, 11881547948980), (12123869319032, 12123869319035), (12367734934350, 12367734934353), (12613133567937, 12613133567940),
  (12860054223507, 12860054223510), (13108486127754, 13108486127757), (13358418722986, 13358418722989), (13609841660092, 13609841660095),
  (13862744791826, 13862744791829), (14117118166387, 14117118166390), (14372952021281, 14372952021284), (14630236777447, 14630236777450),
  (14888963033638, 14888963033641), (15149121561037, 15149121561040), (15410703298093, 15410703298096), (15673699345579, 15673699345582),
  (15938100961845, 15938100961848), (16203899558263, 16203899558266), (16471086694854, 16471086694857), (16739654076093, 16739654076096),
  (17009593546864, 17009593546867), (17280897088585, 17280897088588), (17553556815474, 17553556815477), (17827564970955, 17827564970958),
  (18102913924200, 18102913924203), (18379596166801, 18379596166804), (18657604309556, 18657604309559), (18936931079383, 18936931079386),
  (19217569316333, 19217569316336), (19499511970714, 19499511970717), (19782752100320, 19782752100323), (20067282867745, 20067282867748),
  (20353097537804, 20353097537807), (20640189475029, 20640189475032), (20928552141256, 20928552141259), (21218179093293, 21218179093296),
  (21509063980663, 21509063980666), (21801200543421, 21801200543424), (22094582610045, 22094582610048), (22389204095389, 22389204095392),
  (22685058998709, 22685058998712), (22982141401747, 22982141401750), (23280445466873, 23280445466876), (23579965435289, 23579965435292),
  (23880695625289, 23880695625292), (24182630430567, 24182630430570), (24485764318578, 24485764318581), (24790091828955, 24790091828958),
  (25095607571962, 25095607571965), (25402306227000, 25402306227003), (25710182541157, 25710182541160), (26019231327794, 26019231327797),
  (26329447465180, 26329447465183), (26640825895159, 26640825895162), (26953361621859, 26953361621862), (27267049710434, 27267049710437),
  (27581885285848, 27581885285851)
]

private def supportGrid310SharedP101007D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP101007D32000N64[i.val]!⟩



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

private def supportWords_packet16 : Array ℕ := #[809167770128628566633364035748384443809438534459123772582400490540761447358900286841694425820452668005881996896183238477559314160117030547898512349889587572229809846777656936024472390239706763803255714748821175996072493249299242886427071190949820820521053624610114666260640067638164376690471938828005788080325484742630221029622380058535529919749775343627116363434888537146944685832769676092654073793155732374477871,
  990772732927159005704230287286262994136446654204940593192577517014919332413886354196925188517962458894858206273021831931218673674790351237189264146696371448224125253610145011120011396875610728791502217879282733055228258586685123677085078670876382827676527105212583959319299638009056746362103694973417668150591753792485808871749070705258300182539386229493173179827289690036898894632701112454232352278793640253826167,
  775929500872695763772560944706163745770351335607966832340763810816550308596427960692881042447308924102597276585972968041961141190776948915824197823776698885884003258207826279027457814037427866963659326054219824503351428693287877844367854816132801892217732739940991406033934561211261055887773602218417367657393575295215493763501327798201683791978747209586075599129975015867245311645300563400998008952830828063554110,
  482170461429433936184161900416133894888147614030553533401824559278768165109413353728329220768629131183770690906168891289311007345208576323128610008102074260720960766158459068230692187505647444035409151070111618781391888581337760712956865050852430197467704484135151282706869447580974184129337845359637299956446969477797414411286482171762069631478582455135372591849157077466746772862955069529678467936411986134005141,
  473913096111735001426910581100979975630951538967365352244655064921449610682176076840134167815406544978635233748899424640725734262614454897893848850196975328506419682152979605939275522687808597746538294168920571260860098293624255337604663291322611828814546676578780428039155627605567558024308909649294489872457379581667397001363974083796329890721994096351485410244508276172150161679526693593972306379627839864512062,
  832096683413917027860841341510497839108385441901496255188085625050206760650863712330779891090543008321561323555298752331029200393881918059902835823574006317609560211592602571909483361461071149553072374292040859002320828761949659048471095918340432400180870759036403177037183564070668073375040988210938399477974862008410518689855529002810134763420046242927527913846060904533843852946290976381325651351101816724071314,
  464489786804573267119290022562855996818512821534548798430274403525230758816004883269443492392581565829665283386120601298547438522005973567536821932403799288262243278196400248046660495283181733383189246796158756606385337453443205747089576427136314814288752716381221051704066458987927626645497217051868507523789416362199559604755126816824206551845751283152182182098351632785723965867850017213187344275464588647082113,
  956634390963254738501871160321781197560542391905409741497821170777064184669472442142652046036781055171414591789168204866772837466004913945406946178462734158098592349202320219240919320746607289341864314846872269523218490966025725353438304470430597230491857396452419197847830961766587783230062297370108178503630354720811895249130422672410805564662478293012245924251694372597610385042710322577100428820092422420389984,
  996778398733608794681336210676580110503602111069067723834157613790854887577747078977029784561371535770499043622531697756062597957710423712877323663151182960504192595447635411399179029113941887777590443301453759223483947007668578132416162125984926504897278271284651193502571999070304600369019804523046378389691965775924196441095871861355846393879259354677179520512557977893562140895943515325289886217219137607677774,
  1192577163153557298040683577551708134877063199675979223784802838907821705542974284640912980323378240561280233088566471531539889580980388656960686758318717969450143473700809192293437825723607549648472261340839429209011613400787869625347495350559577259085011158202375966808681607883617633889712949533336256734148471630003212961579162435263151039032865657433490066889105038997141963258027098307745999799016890450480762,
  880793184636540500814703715997768637729162843851217518276440340361149475894467862991137827755417660623483904900766556688895969333856242598489228038616043226231154087533458361490511437227111171750755950500001076694502592029599894897233370662396940540421067899759979320040572629696978119365452264125682941254632993836618314569547544301661861663596434470932347676513862534299472678799943277515920475454545615828448289,
  444065444506321519471539487697745416648281370365451290795302882766186742212907737633896003817965409344241069825105576362379775663811051276987236020779161917036638544911598543170263134487610914558582961943539133568031015644569034090937294456066554189456777279437989878430272929380846517809058029396472717528338530120452099161990739520924068629222593155776326427753020428119138084715012785785471500390633887720174786,
  673727501563687183430839394874799660933983375429193394142329119096677846823547057983694830102271504338096147214074946039571884399551567873410980264345163371337453529933387800695684035030554411224391970924972752314004604487791120616579844919836621801525338396333103758180819050917350232803134532886431973381032193001447773502857496471718300435848400029540974318950790042625267609615982190257130643364461606881199680,
  708255611747606363050218855376170334917396750596047501133604497344465398773879636696757655214422286397087392325775836878152074868015673141470610944591879001316626427748834374021841294585006090993968648585754620652030079633653438595923844878169990168029651848272452194349074552955478648887664533689738019690427825835766179679293676523856189195180119922541502513838809756262785630988302934780225425882576148802936288,
  741923778157275977459122779887423848297658673712118370306419554581986620020984032109842858662089436224145878335398189991542239096915789839485798565468240547653085459551047890678831996972030646278216392664904904361410262409365043987934882447721547713213692248714218947456913825951800855041799957187209363462841005197965613736474770895623923891999577328222001251930418135462837946167489090663352055836893445314707341,
  1106198415354952468452026923583186516819686849673682938137334876283994999192684206963002866069535877104784965378040945867078711073303851848700688308258855326798929052877118731626184143968926716035332791317725257505756722037482481205140342384870277280050697996147049757643800510583390580141676598151763484413145389346213647683099137803267792199233170251193680883490696252806091598970340709571905861718238214060690316,
  715007608197718889516051836940585449535869917835258617357194168782900126285168570926002041049625233028407275975024296048726190999385490734647508869005125736871934610298199130413491276833386988737968403906355260659998260492171159769284491689683063777263337140555509188694906665682963644975460278218461635706259741236469840991782210354754620715425906743999007874026874708679103148203635218791599156271157916326921670,
  659748712687176369565412588689097249495765843407837349015902698323757586067447424028064384564307359267395802136137607756442470562427236735949667478169252375388651079235780160995450222140669415921067480184450715171420719945753967598089096613056886608845219121814981885983189885904916001692667012048203833076118064788662602549962514006706776512247941226209120115124289149979504640000682776954569692597905004778252830,
  1122044244660221186283958809158886328973954385650629799431694963492969077005104312191570909974028869270580740935617860824166600620881949887671311979673013939789810579383588775693092269958577120472571838112622265747177626202111109288803454583476241496152721046644174683166112867566450303390101439963033662728188268530549679201025753882325632208978520188001273162309413825159660458241050802779809961888489966459170251,
  1178879173797159987897630525243868951386963572363433903375984004411501153692962818051638976915988681256609850279148331147925380575193840148485358696425841190110456698017918896455433585123647614799525365570129802444722123676088996907108806087833601543732099150102232967880831661498540446054725775970781781053821832799069329770948128381617127228561775561456722775841074608186460616842415434423587647428269285798212208,
  897006305729587596065053720786959005588872996598001352879422623011264517521730386246408791663934913360589065238127475819772728462529868479157571823458017477533099348925622181331519527835769402542517770825351635886273768116438737840915078714951700156360076372809651500221429286103658954915550713300757629965965450951677043645742784062949302373949898500728968060107889394373925481149822541124376186244105064212974792,
  1134874821395880290389265563801474538637453878684406699673242556675453399422676897571477411209597997171810690091653387738859873198095957842506115111120670859142874057295779524388064377247850331315947445173581677575230557605647565407342006718139661097627598626801678890675988848081294750886991723316330575067575523524896776475307820464127967129721742319191254246771959066855806991881448470367850856339978649296111435,
  645347385509229765723249739756894843792185864028573721483124903323647334868493776414227739332398372420860632474330951545559672512553093847937324599809911081365255758676663013361416806109996786490362527839720997346502059609844287476871772781975801049934591794436964279503995053809875300860585552784550637410083112281697613457628621478654740743168224767273132400950865939844948280278565983079805158869207309121607723,
  1167994718832442058817235560733462260445786989110676013708300793970845084368983288156947190912964146799654715286028020505152432660060914164321656169303970858146147852544103685970127096937141258720512373646828441832205745843971155826393815061783271632725679747853452728515465033929886617579251520142130500259058516763454711935915362793324584641105021253228232640854824786803599439932691612658559693328983718437554021,
  409814375995727742146021959910645371678265255500634930853132910320578213572466668574663003510818417576712863035255644786353289117024743143374248062046247511866024974220369621682231549707647248836217518284194303354642712822396867719712949918147515989887321580948502715792695255792602371011292609343877386248475511514673366804182300456670554979327758247730462976774526397913091367888287049786233781093624916736507942,
  419391310048455231750824780724935593831997160987633917916910020619807617439731848693890330181878862094061835786740572931312160682370777571587100889891180191659393635791754673973978591480178396017492424544652995496988150044002324927226606409920858962041651214540143748558595666157396983974106749186153237768836613023351489896878063623438350894350557826566156496768963593155774728140398383851966129800751368076826810,
  983699176771187265839431309751547721945891463456332525351753538188544803174498043989574311500929585297582475030515433074026371111503848545397903808905898792560074044062193147296650526211718475491476455024558184691714981188186888718119742223865042942458141851263388338060605539604558526277757755901385298587016611192787469971031014122205102281744750269594759513451879768347489215489629124480695850201080266880131790,
  627045982141881831535429908882423567423301545010658852171738647692530701045845007947464149703963665366357508021256477411055817270980980387213735036573680097168075438889149059409009595611502947130809625262026708171533640606507089017208183879017028854259427314882528057606991400096610186269575514459776673362002412813748551941566277525448970162916481372284341526360280203610818506477132013982621055441707681300285918,
  584100580315497509666457946835451967526743240074144830864524084096527302073329930634341703525469341905689981650370429912118183303766283146264360421518541132987464524723094020450966975594029042609745853603698391853223244200571229317101492159393144518810877279343903534254693034288740545037979093664148247126709853010650217878915928307022161671744800423153862107727029216762884566995137818545047033653772014217730094,
  1050808258562122754271905535381923618633433780477346312661562482477745639279891862320933865593108211022499120090483001035791662818055013300273431150266127855469460353273443321913077219103232028632436947445629877561349647787485562538940208493140821179789098186160028179810274843435564627151848303907682442704267710071955897693113165325496874620919669262403604831220832403801041885992527021154993007167840702865136209,
  869694435557139129092970937998370983866003510136202665767772506579992965229432672875038189445510963101470302184558501696556030128054707489296543502865684662811889881746925928736362293219569749263389917543202755243129630564528032335184328089623695478118087677126534688017998800401639381608451140482340601778999497868193800501409073184175735777777611871712955417381235022533172895821807489949042326805647758758869279,
  1054802856918760921713014817179889882378155692446450201837012403617780453887358776302664795002963945089567676170962291675479248258810401869961508840763640188658983784447683537116490845386542476340034407846649829438217545484784829866730886443790779866230413512112747123709242446716834186489880823340745842899894465868121421389152402198985826475240200803726933828221935737968966303258819870253945787002770324545823603,
  1042432964749052592286868870816268330809797388216576656947893699546546462841120543002588798164263180391208570658496151696723119335112629810402224831026545320998736813995041090841189844513766023384968878055673962409410503938380438277900431601575282073106404329777473933828858430049229167588138749204014285179078242996297616448550159090101948861463682831886403809376412220329203116460675917353227247017694151537532353,
  389964340097080102322818403766385404434683095081443662388852811569528403649978167781780594098465319408501298082990227321472504505466594735745518972578196117347003973040719221371106843150295106001074617013028811520255824951453541604620019976843634757179551561140148452178350789191857141879138606191664975942041271073549756677919435356431275822166026580666628714320400241595022489986972857691599189924580179889746714,
  627111628180906703157099172055902484322289628031201637223066273611469623266989366371734666503694600509396358143013198416832868345171461859287854237168629800290374758249470240877604730648993591796823104346435151732285938292689350511341734979272098707245142325150516483565378712553941544106539559474110136190002422683910333352879369290444211932080733796784786628972545430342680189288246454209077413173988262982573989,
  1024814095332384599890928027504352515190896982625812245876369415155242668396536196719932503161086536427339067789530956649949159660396658703552202390543470970414327707873355059718602828357250184909259818084724368896852957187635385039528856252839513365983733451221259285667694334178322604992843035841576194762550100158757571944388139941813925661966022680366366503674529858471588847018102321105058889503220533612502499,
  1107107581485873177311347576287974328724506022298769601330073313416421768900423718662223024116546449975867132070652919644101928858108916919784451979270235755849718234516617217476008944027534747808181502007746216287147021509088168479815735679959809012858988847194446265278662979912890443270256143451932534825631663463365067633096758476218980040742025574991289738890416301000494533220202500412814686723166188920962135,
  1075995611695590728165764541509850868550835504329883944603844279918906979523236050777337198634216321217067818671709438856108371103423916957729200057095671183326914586934684595204236864875385035333473286336689334027952301238453833527704730183750745576581222778536958615750027952008276775070161807512729707539600546547867171894470854739715330736557803665849839695538648153492522723610235553529251879876762395837439860,
  920867196716923729756125976220715854670069686148837003271473937314955881324837909931894595456384793511459443995112886020963426932676476165130139124009409951039787852910220818387091373460573403561144735295814204445420071138878302925386648897599901918498031846666582785572330803917534720667273951383664390389810356170647692380685190976271695168958846584157165447099106704148021762809561494014758660245013683578028129,
  552649684430604618183865907329085656998026022021925551232330994779819414813644071660737394933547298887504307754435516036236555039011132915678641451122676632899237776744001494506787280008392643358026096219687467487313911402097804151799799948347217649927071527582526291899376969063173658163756872347680223246014298866512863029542242090495127999056589164641914862450947332712088697473269644916128937702664369659783079,
  1028065040583336460226175176425429705646172782680798656150452862390944140731312470263013863140768026736014560186381444092968538630943532563811892603692140422981520763789110122132614481570668950130901045823975263179261191555167160208488840109760606444181337388853256261590947645434997710809669419696119010104500962923352805242559423946145499178642759314057005604272859276605297067427746557121433798990491067091600843,
  598975781662808285527113309514162889489384426253209414830298702699485482179850043063341840814176836593798717327833284526943432988445932908933839098656166511318208577165401028248308964127198117445104455462300363169157783907551199261181070498281469794192569573667527358905910264757247898489364147459436168789238316594560479968092170408326726318885765635926552955422249086945996334774141946274431822682275142040392837,
  1069515272847935115643040669166505466789077167576012438057406140549854432036606262041265192208345919029183341066895565715021852050535777094026009801824224645221748382116451377761198160942667433329503193480844493274979855559128491012692392114403458945303946141637947589817102223477299548314239459771048873896101682047878093841258590591741708610563886853486368630465756698202477042564597760216874275576061166484731665,
  608692412815516918343662770935663025863824771875807795801262886136381513444144650286597559063685195140385814014960412876937748298678735577819303267678646821032574149096481294137265074583767397845545171199521923236588488219030299700186729398544917123627463576272567167802326320664819453952636392788866528671936672229534878317590675063492710942569671213660787083606956515830356363286641916947515107810628162382144220,
  840091348371825743139282981742498150885578711806302661979181368175726841692567591274287870609712502101261688540559928126624118448693916065139465915819404515194086832635536904508486493609872713617207667666988052102433117351513036295524189454714542783895389206909055238884856535987476389965982136068494017609896259342665390773732727709764632790129612029432690108365507793934655227583694096593326715796525195438435155,
  859667531866816625731699504292795757804634937977397814776757853218442619186306684501454425492405297227459755436046984432476378053151764808959530175943892487232333079871514877842354095930391672398110906677743599883836099841255295692882493097083849570390795122699931782243041145732832873556406276188637714868661078336728035453438506433471456682260232596608701475067993023411185647827419177343935450425108244139560644,
  396291852489938720414204456005529564500327991133719081531406153035391984332732844739197833492755357226723748643484538774564136624315618808515703383611603692357001939944879022815345626339021952923383081631254959961162593762553681195667745867982606028374963814363798326723972408355250837412417352860608273095442130062432864796832967774137567094998705941405258139625100949127179370315122052750155280718241684659152795,
  754530255201874596424675154674154658537259041392957279030592892500866218354416943700079561976455457913708486453933409521570683916236776595231461968076819141739929028026999970681570907408966663012205929693630548294203070973679598383293420317802504773886276422309862621455473163932213978577839599566029285343722975856626036190665767901394515080333014533430013877475550735462098230032699296110750673789865311713119753,
  541355010604532709362652028951989255343898448239678852762867227975745687823936803882699734744043988165923396539039457714897826028220777580403785445165745758751456907688682197285253561537985963698473163507760601610861053629986130104064796965140917946746309724416976598109763269243421977299517247854607582931921788453731817519529563089235424492145510926539151898523402927379147807114488663079704965043566335410645519,
  595209633441831841401382426444266821939566213957294405613043989501318295782419630398202738993038601075271215310491213451812426601099751239889249698941533320613792182845643029060952255060569338713845612257937787011733720255852671746416920057904971492409695876911943627743242971511398453553011007884821233023608977827955960115737963663313323150281851150619496525351612894642983437771908936919555463192007759760662283,
  440345926351270346425334447685492781907195977871530015084824976657090659099835987856881462680029411492589639639736113743142424818654703317542326537776230350924351859593902286903303400210022283902949977024039979394786541312998414146102146925831163748599086959748080892352340679505844169314408243554427260762761846247862543896686401737417348997233984409979061444583151846817550280322411358223955864827072656677768713,
  30271560912083829681493471475853332842199540681978351565393462202790422745507623437780465985716733600398626844989626411774083167804910339203749199183226666197506585964440860841655018849018848070243251949922049737603508776089550460872338721937601662133547423678389398553030685154772337076196254458615850528187359]

private def model_packet16 : ClippedChartReplay 64 828 29 4 where
  core := ⟨⟨(44714367239/39063100000:ℚ),(461496993039/195315500000:ℚ),(877/1250:ℚ),(615282982513/2500000000000:ℚ),(85582401867/500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP101007D32000N64 (by decide) (101007/69007:ℚ) supportWords_packet16[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(401/25000:ℚ),(401/25000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1947117613613/2000000000000:ℚ),(12180477/100000000:ℚ),(795171/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003099/5000000000000:ℚ),(3446119/50000000:ℚ),(401/25000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9735588079687/10000000000000:ℚ),(1709053/25000000:ℚ),(12180477/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003099/5000000000000:ℚ),(3446119/50000000:ℚ),(3446119/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2057022982513/2500000000000:ℚ),(52913/125000:ℚ),(6431051/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003099/5000000000000:ℚ),(401/25000:ℚ),(3446119/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9735588079687/10000000000000:ℚ),(12180477/100000000:ℚ),(1709053/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8759115066593/10000000000000:ℚ),(31709937/100000000:ℚ),(6431051/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7166045541593/10000000000000:ℚ),(3309429/6250000:ℚ),(5523789/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2057022982513/2500000000000:ℚ),(6431051/100000000:ℚ),(52913/125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2057022982513/2500000000000:ℚ),(23351417/100000000:ℚ),(52913/125000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(447362791199/625000000000:ℚ),(14947707/50000000:ℚ),(20135891/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5817856113853/10000000000000:ℚ),(50648151/100000000:ℚ),(35941647/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(414936641199/625000000000:ℚ),(20135891/50000000:ℚ),(20135891/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000007513/2500000000000:ℚ),(3446119/50000000:ℚ),(24611319/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000007513/2500000000000:ℚ),(24611319/100000000:ℚ),(24611319/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7676623038853/10000000000000:ℚ),(14947707/50000000:ℚ),(14947707/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1261065083429/2000000000000:ℚ),(26192261/100000000:ℚ),(50648151/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1261065083429/2000000000000:ℚ),(50648151/100000000:ℚ),(26192261/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1042940273429/2000000000000:ℚ),(45691033/100000000:ℚ),(45691033/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2057022982513/2500000000000:ℚ),(52913/125000:ℚ),(372987/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1598679427139/2000000000000:ℚ),(42085193/100000000:ℚ),(11370153/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8759115066593/10000000000000:ℚ),(31709937/100000000:ℚ),(372987/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7166045542903/10000000000000:ℚ),(3309429/6250000:ℚ),(254787/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1704612107139/2000000000000:ℚ),(1259677/4000000:ℚ),(11370153/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1743495767399/2500000000000:ℚ),(52678461/100000000:ℚ),(9773643/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(447362791199/625000000000:ℚ),(20135891/50000000:ℚ),(14947707/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5817856113853/10000000000000:ℚ),(35941647/100000000:ℚ),(50648151/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]































































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP50603D16000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114455104255, 10114455104258), (10229321200741, 10229321200744), (10344596586746, 10344596586749),
  (10460279579580, 10460279579583), (10576368516193, 10576368516196), (10692861752791, 10692861752794), (10809757664478, 10809757664481),
  (10927054644897, 10927054644900), (11044751105882, 11044751105885), (11162845477126, 11162845477129), (11281336205844, 11281336205847),
  (11400221756461, 11400221756464), (11519500610292, 11519500610295), (11639171265244, 11639171265247), (11759232235513, 11759232235516),
  (11879682051301, 11879682051304), (12000519258527, 12000519258530), (12121742418555, 12121742418558), (12243350107925, 12243350107928),
  (12365340918090, 12365340918093), (12487713455161, 12487713455164), (12610466339655, 12610466339658), (12733598206250, 12733598206253),
  (12857107703553, 12857107703556), (12980993493858, 12980993493861), (13105254252928, 13105254252931), (13229888669762, 13229888669765),
  (13354895446390, 13354895446393), (13480273297652, 13480273297655), (13606020950992, 13606020950995), (13732137146258, 13732137146261),
  (13858620635504, 13858620635507), (13985470182791, 13985470182794), (14112684564003, 14112684564006), (14240262566659, 14240262566662),
  (14368202989732, 14368202989735), (14496504643473, 14496504643476), (14625166349234, 14625166349237), (14754186939299, 14754186939302),
  (14883565256722, 14883565256725), (15013300155158, 15013300155161), (15143390498706, 15143390498709), (15273835161756, 15273835161759),
  (15404633028831, 15404633028834), (15535782994439, 15535782994442), (15667283962929, 15667283962932), (15799134848343, 15799134848346),
  (15931334574278, 15931334574281), (16063882073749, 16063882073752), (16196776289051, 16196776289054), (16330016171627, 16330016171630),
  (16463600681941, 16463600681944), (16597528789346, 16597528789349), (16731799471963, 16731799471966), (16866411716559, 16866411716562),
  (17001364518423, 17001364518426), (17136656881251, 17136656881254), (17272287817031, 17272287817034), (17408256345930, 17408256345933),
  (17544561496178, 17544561496181), (17681202303967, 17681202303970), (17818177813338, 17818177813341), (17955487076076, 17955487076079),
  (18093129151613, 18093129151616), (18231103106918, 18231103106921), (18369408016407, 18369408016410), (18508042961837, 18508042961840),
  (18647007032216, 18647007032219), (18786299323706, 18786299323709), (18925918939535, 18925918939538), (19065864989900, 19065864989903),
  (19206136591883, 19206136591886), (19346732869362, 19346732869365), (19487652952923, 19487652952926), (19628895979779, 19628895979782),
  (19770461093687, 19770461093690), (19912347444864, 19912347444867), (20054554189907, 20054554189910), (20197080491716, 20197080491719),
  (20339925519418, 20339925519421), (20483088448286, 20483088448289), (20626568459670, 20626568459673), (20770364740919, 20770364740922),
  (20914476485311, 20914476485314), (21058902891983, 21058902891986), (21203643165856, 21203643165859), (21348696517575, 21348696517578),
  (21494062163432, 21494062163435), (21639739325306, 21639739325309), (21785727230595, 21785727230598), (21932025112152, 21932025112155),
  (22078632208224, 22078632208227), (22225547762384, 22225547762387), (22372771023476, 22372771023479), (22520301245552, 22520301245555),
  (22668137687812, 22668137687815), (22816279614547, 22816279614550), (22964726295079, 22964726295082), (23113477003711, 23113477003714),
  (23262531019661, 23262531019664), (23411887627017, 23411887627020), (23561546114676, 23561546114679), (23711505776297, 23711505776300),
  (23861765910243, 23861765910246), (24012325819532, 24012325819535), (24163184811786, 24163184811789), (24314342199183, 24314342199186),
  (24465797298404, 24465797298407), (24617549430588, 24617549430591), (24769597921280, 24769597921283), (24921942100390, 24921942100393),
  (25074581302141, 25074581302144), (25227514865026, 25227514865029), (25380742131763, 25380742131766), (25534262449250, 25534262449253),
  (25688075168523, 25688075168526), (25842179644708, 25842179644711), (25996575236985, 25996575236988), (26151261308543, 26151261308546),
  (26306237226538, 26306237226541), (26461502362054, 26461502362057), (26617056090061, 26617056090064), (26772897789379, 26772897789382),
  (26929026842636, 26929026842639), (27085442636229, 27085442636232), (27242144560290, 27242144560293), (27399132008644, 27399132008647),
  (27556404378776, 27556404378779)
]

private def supportGrid310SharedP50603D16000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP50603D16000N128[i.val]!⟩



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

private def supportWords_packet1 : Array ℕ := #[440413802773011330313343496794979377581124675596041127965328036920209823888648510293769682636428211322892336406917620694197938055951171074046725199247026651775530610769036912587664580463587511339977060736041219473782463790601937737571117163466544284529542971589584232912530848226791578365503545782363270757245696924553846882261729624243635650728488606476727029844162816197178588097676252719275320441481628028855316,
  1040275588340859573881681676098317097582680037310258004015234442581445077497986743403901869787234927391868089038128508591207207396118971488152096733362542267805119426791301394413978954575508314931171726727152809187933124052203081752315808774570484139679685103072799079813369300014907811471331558798905739196311023373060431772245808944469707485916151224401033388872410078237763998956194596653784226667706852659156798,
  975453342804558145945981285282830006690978849966085048167588814515189492161613219826811966052656723195626444390754571977459871872502696830098482867145709224415554725227308292546508438656839951913609333749250167327146341288224246193587022233627295080322849481946955552879078929102343119803142083951327740170050381704097151999022169248679458264489354249210797823521017095617103858530013894384590490374325289087924703,
  1054192725638446892272942524695957718261812768137401993970402950901159352978797113785180485024050456157568438553778141243669751384698331377529764958103007662036945792926269817958949034724690259338425167176309437605411074776493230654326761369894337801736476098893645632843023806799182058043270306812584452199512398796280325159939723958419261441606810611130184983035625788709701518794575299799361052165104592302155057,
  479166814714933341511408244876372793446121351959419934330014368490893307770340027671281373917439947937090960744786230984205309612112492726061239172290063864015909365889299369747832042460050410208297184685851959587515883304165836759357058050379000708910582669064458687921292807124839109738218512426671479778580457623057947278102134005707169692199788774648673094567788706189902893332008798439929429308543334388596928,
  726452299712133971031547416008962369338156412592438944677516536367568345337351595047043044447781026542905974660118579973499600551952846269296885797355845705707628977844232125871529619562689545355317113480523241243252483917036050967507809367299057813430763455914962333459849905367051002573395468270354907147204770257715452570756907292260425225398466237868539446902210219012446486407745136286288978288160464166135683,
  770839015122686780745558208694456489778919688137142829276941773940937202911649770081353397437643105457845624959450103313273743380183152250555577420679052176495589952024229057016543262449032598324731649417527153907263154859302489890919403350902049180586349952036691640825799254859285810383377383657677043857840539177127902616724311682443818944961766730613337877481751174430865307470443328185035619270669328112788919,
  977377059816469137516002726446711192078648880158527582285310828072170877071875459512645650238694158340759033662501919402816296973140859966885097130172424447643784736640787163005806091489787453416100737777889312359456458989545781708118209177668508128402411062911757741817261474803185641687063517714428153841913197682638350723918361666545678123548965455002150994752189000240929405418470945358162890546403715520181369,
  548685325479824611734792389190376118657719881889561490358150347748099036062998599407266893975896314919913510876440586663756770295728110517199076284212947607464920744435062044625006970768797514790354045431783194583293170750005668293172044850561489654937293732080198798648005645446923778991310046668610240115939887623960344217893552210466591849428000777654336321599011722640432536961605802572631212325243478840754403,
  1031952669600662208319293697815985675236647447853869077231180200066156846980743367225444660563711682340601411950571521660993245860514215382979091637698491945727249085299820862865393983558657815101475046255295610806533716462471494425354140253745164603445428167654669541220352460907519607341987671193104586191136922336212815613918042968911736626498469005045008883949715949125712250383117996286276911616036735451905116,
  662036672249038303906328993028667355961370627878105081091939597920682867054560312430523694299260520068268283706110274170912777044911294690213636586331175746796340980540613178407215837410393362120116161719751532114400907115523524062686997397369575622282867072642711091311836074600411469421618938887578228830191312950917992028756242177607514923178022989688789448768452321498532599852795597605764327840947030468428222,
  851354498601446068435611015768492886456887643325761734336626316602957059007297205551570867563974335347191812826180069114282360325882496672094939004046181006256756858166513967558630674739784564862317822987026062115511162043055944389489663881528302021366287738425738277309593097440723547540496111356946347023847936068635043884005197750807496980155941805610162083117262230668849679350381374291737039539585820106137619,
  451830903756142424385913307636669972065119716419206742675480948019571599575045579925977948759903471346928138070591130784163890801094556101996064098226877353110985861391664201526895806808708835864693739467060617436309453968734618455062502257211245405501405977001753331806395081469463976219410442250762984778344380779151474804919224128644220741786281683886074080207192880264571779641673163468052249834727404002834860,
  790925169478554413065073303685343258791062253295312376565339703277976883978061545143768076633758149250884227734389872327799814730323535189678043424436568864698513420543097124185459020948643434188002790187559418059183366804654829558072325219773162948980220022585962020893964959081788554865284388131784723010392314359761208824781932798645347139576114389673655592723876110785696054677604286325566563992777631496110610,
  938894132433729079725386798988020941148032990569099327641230558914328736668051574319034578836462153525667347283956852607998206984695742175852899374969506951192938670776908273068410505934379793071785732264056245953675484221234482131888557156720020231182932172822122172728258116504893176366139495037360342499124131360912662238554075587406870705964597934848738331516378056127695824617771235594957102438656117459992045,
  508943610799852877940345806852088917655026113982253672670724570585235249292569273649372933279964922289421786627751340226344778092015590945971851582196588928973079333772204701211205630276479517485281015944033143445290408714329108778582708049511234966145783118761548453098633802793255838087563093551571048777056237634659899567853907565405035862831137157065323523524427585014847071878779426236150200327889475813976695,
  1165640633095177892105794265052890227224600511379124259128528622413863228327152924279680500866925245132774406233435375046800489767787111268146082749079476658740883952923374235101517399875904614002491977475419788323088388968457144682330354851395936005795147170601240562393306252222968978242934412780317585480466517825327983881360973065962329936651849675146776521138780958672690171641921855089530767290623723710707659,
  590954698851087364969938241096395957024511767825051957862240460786783850385107297363232181884273602726146168896143110329871271322947983071889986611376547363600085210285852480506740648920689888264444065956932391637929831140363435684092918464859675616729613422391791220984472816419480204464618679635440882900119722014166994862781779638458560355077478428129157089572838325879838292275094524416150374520575263378795578,
  847549889037433125701043297150621142931084199375606738384409683098233244766043754881424506877200636304700699035718967266136292113912058945272944194019338777248969275185379968597031935101030310852573648667416452364527392019124940031540795228475061725201729944444559113165023486835680793500272057457498991043143701939409414690799667560078080013217968618387919600805419870799122665366308030895086178761757338410129162,
  896565054747309829176657025474125907011691459346207600969080256795129088256888942178879128352694259248651612661207839651145793501634597878625992883106565892762050187166991278535805987278208608769623728601650409830283260361844972042640916835164419689225020688124079539385811910336505939060469162355518365449507169792438679909822814616413486015676650522288472546871643889952359482072862706847619122736455606003313560,
  863977433819656506262822742380713641180573750374148208561640602769518272003292589129021114391261113525307793065564320587663685002812879406367477302265838645265018958288850437283419067152055461140407903586926018241035450988790424578492975904301129705161565644722787031448733488368352125439289559092155230950677061846671398857698261901087003729785706586720385773962956210056652771949278997890516670551283267495297728,
  654824612580115494771794611617829778776148350158668042039858659461703619622398416997306675118657547346510741863349446793001295670548598871241955462210980347123783873624624018672145917773026750489356857439613072179226318384293502357748865535903415685047011171293980250049321663612070373130424066957015008636568760766032504449518173895984973276422315215777618091843899190309498540343914824358638249738842522388996984,
  660446698513367513769076523830727812376525537516699282374909523129189080956928536472504853199301669381186918237996156480974990449190551565606233572189906943104943950164029916429118717060602183608344102643417727313641474093052856679550913071255981048631530857805560692153292194139119721527904191438885899415144106387193589868316587133663295346641261980265859081597735835748085500955363844113054482085594401371710526,
  819756317849079720704029752877084261573912149191403282983933107160069086493238638902287568316153076315302978897167314063248595109281548418983248419241433171711252282210900575431142975528633294092751677632121015799311523858779125902548196944585190728896762373279457402769124101525476756275617220587787405280762562042449898016796107226228448349284212193514494567169863851461485272440118640031359106507044108185367016,
  774958891439880780298660434634477314002653613492839076237194334977264766479197721196372121123959683932612840788292165352717581870837550331656603542908401992053300459838237193054349040498729777395341635024181523876050459480739452316933099054478952747861905237532204931890790723998178886786103436925865275297547764908490681077623204314082533216608618261644082629760812511886302780828754235671567326191311172563289531,
  545783781986813639920647983308242702522901678053991121710561072538758891009365731030364606572609096983318628175766661516483150795338360199225195477936454816077647451292820108695108278207393545482534568727803870296466994293187746958483327469877929965174250151607504006219929950104939311463608243814791896803615979776047901275078430702631641094153991973783929521441496213240515486010310503942073150012400407945457748,
  1075516705252528067480304118907248219332697465945923767233072067074010203048965123788779883913328255272021885260243965544910302029520696535814724522560826048312809912998426290505429402858417391907629567494195115543588695025040107550716235350662998983906823609158254896916390525835743129201051267060981033341855031826816497383666333838695383002073073553767587843855976581981216753188781155904995864563720352158184095,
  627066274899689854137094230696510168703316790770325010944505634575829690661724519602209048700627214119289616436697948708051971546525143810196126296823025150756743837321146169381275266459078648809269728150523701046139646494865400073075727116655916237696709748784386756240965312998981617730037425795207245793792724996911046453554831233035243039972000895164727489596890066530833085368981091737567836172883833351199206,
  680294553772340086914949415799933207057647232039289922484440162467749065405872683232102271417663467355114595408852158352521442205870815409373403690079176847615023582284371621961529730226764956594133814155568960663628748614757638719571854698867777267575892428725037347157242947247687717061230345966521783583217948651063040117769636242050190328847659684881532815475950921289448442870441249083127426002190289704420411,
  476278683146491875888853406615877575968168901632077120869165897087580752767988512388465326107171230115839841283704401608283691720654906153995294123520334519288056984496220930331034510699269631254413330344128821382495640500256768755341181877504129345340315626048202877947180018737191291276317870619178536217942496278594643064913253521765499460326567740101372731732953166569968852758155753672745043972560323585455155,
  752985326319902924235743972502319732321113627206834640442861499668415841009680292062138052637289205589452998433995123829821391341853353143125495917185860783089418914350613122445047587363004409743100695980376869319553635411143509173164726274729925884423953096058541498176624655345976204825262173853053039643153733669201119699707670711207041593307497424233577499498209435453651080775595943851288091256458647044380690,
  1015207406733573251699403784909850330606372181299245139343762268045172894318577957634617711663691272992839460884876026469981507214965535599280638759721821832735108461884724389007541540603058403412507554015563218949867609386432965892955904105169782977650318959322435799298677890027731069734885229077343741355984998750436375688362748359482451094373737100229736041255165178623056367833420668594320657633216009526099121,
  813019926125369700046644580991613007242618151632696550878207101195872194842317569869284619074936436703895204629106392141697655866687785230420773823460861252839373055270326460006486463376286107340345242902213100073202809955523974757802991317763354462794292180566422483772721184143451369732188047551783962868534407434705372851958478569463780315894032666704362705751076248646108810560727399436982365537511477270039531,
  626368866083249997469199519501214981607432009348947178957600144665059429237634064592284426813204968801450428820924314518073292069852337006232937217093979356466232758575162558304628214168355314984730932621889512225186570332063053033196307641547929451017247401019556898301750312571593723563102193432658985329632175016353014131163066174979419665609879074439789383261428949822754670478754375492560331446164366817118729,
  355597695419975606138543125474436072856876736488555053607289693183434938458504635063209140154308769246803936076899968352435878092312745220187597287947826981610821985213271339187321858756863957223533332581470655471716839751371952105115284388070256942848520399559199279682141398581693041994940612062718160279308546968839475703494501981926314292468868514192587127430748953041098033972949461747128208713635377134756332,
  1107510704202913915019443856146872309937942466987971469637509705569753443158660055416516536248606471876195526639737865463899128558620273938996835996291600922757770336405436544492469076785049687626308247025276296174481664929114598174723902944050350524926190538999900584669919913065326895113525593071475708633564891782631710375121985767520929469837924730212555605532968882378729385016210822408102106774237976234537625,
  625421266149819900489610614499864826239742100481465479790798021843240908474484623626336516175311026594661802928353994321047049069451461879069426227468525041446504764913322843496886751467800870744015238951076749821905916230102738236416085547405867618016471407726823257305683796961090635851300289783612132332997075884685033380640308650180115349482623350413187966495528942859685944921930518257732876189142109773481400,
  1070089572998866651289695161749484520014008471646968785311647294796655903676352834136828960904425858424508138125004894054418823574605600450670863867348414253797539830622726486321598542096447125163647578899233180832813399411488856667207690383704042078889441082993808411957417703390068402291136395164109661686348314816613574902369670577652938239620125108112414946013518653861402038685929451428973427206226011151011927,
  1022390394604015628169433393803826106680632944771894143849123007399665071291144499554343894300682580384550785092473333034744660931028517902191137968001427574854507459999020961277119525030127153922672683084180820911708575651480278540775785219124679109914353303524624830419105445592199102158549780489680884312029767779029383951990708176242065772064791165212304038792549984901929620942942914685660136038426759356903330,
  943459788358558212389348191421401025831002737271144636969576148391765673602962461284062673360503043427279860667138922781921634203837733297073154821572535567903526425610462948789882301211212002685174635795813815238903498785573363176880852637957826878434458326155468100848652722808682906995367148206880081831741875311442011445997616963721532183792309814527657516200964427447378523266878070609532240060538981777917518,
  804800319096464885893174396323290470301519753403385980587488048766537166678042741693053836981098777831264226016201475004182636345256738016925422548714329612112178789502547488899165562159587400646485552852234884391519981871838743372805533378720273237865085778751277624940692720092254672723631399774123087377110440446072582040766284502355361435170514537644883456214928213705299445412028009532730023434404615496598852,
  1064572778757625425526497154060635635642288177542492514180957808601744243088074014585175073704370024626345462096355632892350114503093272369280241990883419891506591865465812752828689911555770375665217862469975734567115057773640070643548665247166129793225337880517979841329426437916077546414278574889358501105396409114251067534362714092606750259312631833133351065622521753700225955259598151338631856459098771717206314,
  860437013088481432207196264794638933229082047290419489331118207776486446035548648544068435805319938255341353885286626277748790815253095756124802835614430364217336469099124193386545181756423158353255187747214047272813037717380290660031432439196618438370663649084705558490720318311798173413669070822457034066188164048958557157033994367428749559373996198104546379947430550488499328632147654656866490162956649821598611,
  814408543576868541066551422375374737858359146552271546871648225804259655492057760622216977820372580354137112512329823403087905717207443625963514397307418489915887313953788856111107612074912175538832153727804575451375579467752759517107687058475823852470237895152386191571748352902370231980252535946288550241936264349641597919621226699813832179253788604220450451755280168892467441265773258597024468165447026499344588,
  432143726249504474392636107084558781353613397656405363002848036388687716746052533587905773344213379074359089472407987301623929508448464078916967775966030134851367272066511297731772923244471658479949345538240300687088433704292654017548737959544553040466403928407953737811054414631371480630125974673670573102305477757410854249971404878782373281505831473883451672506062766637710116268178537060994601828360400073927795,
  1058161920284752434942766347818604928568598293279185691756567823710978072401698629249716889046717783095975330266458455252424572993663681713400089165419192834207494909081950658966472471241109590053619350503870976866703609367327569329575260044778980259472498448821475310233061590760538345940713125003553891454165580063407226701248791170171831503061506323796874679657745050316286996952106776727294525853758155890729842,
  855355547011504653963282850657196494938322981521618399508494080063410181699625208050018549626621901655344222558343593562766962285874468307102979905161394913186961606960236636297243695656476983755762649472295868581524396191727556561060670730934647177948398549044805797185122946702115159737502181819925208464558838041970815193743237576771409423504893952926949163258596728564530418577774788571315761091528490567151050,
  736473373535497312911055223011565395656306581641649622090943818784774491517809431759845048804771745077849269740651645378132617028286096639745701801433886542252379786729581247399474524114866400955301931889218618602605328352563157896901942550076594113558407234862190591463784388344219137434101660932695000421572732651332773823757891657293332433004311256250420613573668041513936006917549951638913924030044151626348265,
  519030974629526506777110556627428340022556255747336355863469425188285431572433677800740540988587271819535318567965673261157491104358357289591016931045639092098114680939095225503708167503341160781213586546286159532595545317190891717721182972502893762278476966500053782010357157097804909781020665366726192626147984486164959345010196333136169672140867679780040734243685926500821580834538038058950706106209554278161944,
  1089264453495068954917734232855001645742431937674003522884846565503666167349147775924376285681604147915111648384941419515120951396948805977453841657401965891099710119230883238673755141282956887324018283643912496890738751875341854217172744732649865080388558102585503151378144551989734294871604897186715010148022831143677261348172159232882420899150368902263873416034656298498696642649030304114628931102149884262230114,
  141369160865017412684183116440907289810140671187171165625649706192449368294944984005182801322704827008704037764454325088564542926599728889366560715603990190]

private def model_packet1 : ClippedChartReplay 128 806 28 4 where
  core := ⟨⟨(119689103291/104373900000:ℚ),(410050214497/173956500000:ℚ),(877/1250:ℚ),(2455731287791/10000000000000:ℚ),(853657165507/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP50603D16000N128 (by decide) (50603/34603:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006083/10000000000000:ℚ),(31743/2000000:ℚ),(31743/2000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9736863240951/10000000000000:ℚ),(12112621/100000000:ℚ),(1573737/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006083/10000000000000:ℚ),(3424943/50000000:ℚ),(31743/2000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9736863231083/10000000000000:ℚ),(1358923/20000000:ℚ),(12112621/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3424943/50000000:ℚ),(3424943/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8229257287791/10000000000000:ℚ),(2113237/5000000:ℚ),(399553/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006083/10000000000000:ℚ),(31743/2000000:ℚ),(3424943/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9736863231083/10000000000000:ℚ),(12112621/100000000:ℚ),(1358923/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8761118531891/10000000000000:ℚ),(6325503/20000000:ℚ),(399553/6250000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7165534787791/10000000000000:ℚ),(10580393/20000000:ℚ),(2745181/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8229257287791/10000000000000:ℚ),(399553/6250000:ℚ),(2113237/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8229257287791/10000000000000:ℚ),(2913011/12500000:ℚ),(2113237/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7160243136983/10000000000000:ℚ),(1863909/6250000:ℚ),(40215327/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1163532327409/2000000000000:ℚ),(50608111/100000000:ℚ),(17944303/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6640603986983/10000000000000:ℚ),(40215327/100000000:ℚ),(40215327/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3424943/50000000:ℚ),(24557313/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1261165227409/2000000000000:ℚ),(50608111/100000000:ℚ),(6531329/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1303262228659/2500000000000:ℚ),(9130379/20000000:ℚ),(9130379/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8229257287791/10000000000000:ℚ),(2113237/5000000:ℚ),(1476609/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3997798188003/5000000000000:ℚ),(42021719/100000000:ℚ),(11309087/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8761118531891/10000000000000:ℚ),(6325503/20000000:ℚ),(1476609/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7165534787791/10000000000000:ℚ),(10580393/20000000:ℚ),(252143/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4263050638003/5000000000000:ℚ),(31411621/100000000:ℚ),(11309087/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3487156747691/5000000000000:ℚ),(52631817/100000000:ℚ),(972001/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7160243136983/10000000000000:ℚ),(40215327/100000000:ℚ),(1863909/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1163532327409/2000000000000:ℚ),(17944303/50000000:ℚ),(50608111/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1535976452811/2000000000000:ℚ),(1863909/6250000:ℚ),(1863909/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1261165227409/2000000000000:ℚ),(6531329/25000000:ℚ),(50608111/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(2515628159/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2515628159/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]























































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP20281D6400N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114350750553, 10114350750556), (10229110939180, 10229110939183), (10344278865434, 10344278865437),
  (10459852848881, 10459852848884), (10575831228714, 10575831228717), (10692212363377, 10692212363380), (10808994630199, 10808994630202),
  (10926176425040, 10926176425043), (11043756161943, 11043756161946), (11161732272796, 11161732272799), (11280103207005, 11280103207008),
  (11398867431171, 11398867431174), (11518023428780, 11518023428783), (11637569699898, 11637569699901), (11757504760872, 11757504760875),
  (11877827144043, 11877827144046), (11998535397463, 11998535397466), (12119628084618, 12119628084621), (12241103784159, 12241103784162),
  (12362961089645, 12362961089648), (12485198609278, 12485198609281), (12607814965660, 12607814965663), (12730808795546, 12730808795549),
  (12854178749608, 12854178749611), (12977923492197, 12977923492200), (13102041701122, 13102041701125), (13226532067424, 13226532067427),
  (13351393295159, 13351393295162), (13476624101189, 13476624101192), (13602223214969, 13602223214972), (13728189378351, 13728189378354),
  (13854521345380, 13854521345383), (13981217882102, 13981217882105), (14108277766379, 14108277766382), (14235699787694, 14235699787697),
  (14363482746981, 14363482746984), (14491625456437, 14491625456440), (14620126739356, 14620126739359), (14748985429956, 14748985429959),
  (14878200373213, 14878200373216), (15007770424696, 15007770424699), (15137694450413, 15137694450416), (15267971326649, 15267971326652),
  (15398599939818, 15398599939821), (15529579186310, 15529579186313), (15660907972346, 15660907972349), (15792585213833, 15792585213836),
  (15924609836225, 15924609836228), (16056980774384, 16056980774387), (16189696972445, 16189696972448), (16322757383685, 16322757383688),
  (16456160970390, 16456160970393), (16589906703730, 16589906703733), (16723993563635, 16723993563638), (16858420538670, 16858420538673),
  (16993186625919, 16993186625922), (17128290830861, 17128290830864), (17263732167261, 17263732167264), (17399509657055, 17399509657058),
  (17535622330236, 17535622330239), (17672069224748, 17672069224751), (17808849386379, 17808849386382), (17945961868654, 17945961868657),
  (18083405732734, 18083405732737), (18221180047315, 18221180047318), (18359283888527, 18359283888530), (18497716339837, 18497716339840),
  (18636476491955, 18636476491958), (18775563442739, 18775563442742), (18914976297103, 18914976297106), (19054714166925, 19054714166928),
  (19194776170961, 19194776170964), (19335161434753, 19335161434756), (19475869090548, 19475869090551), (19616898277213, 19616898277216),
  (19758248140147, 19758248140150), (19899917831206, 19899917831209), (20041906508621, 20041906508624), (20184213336915, 20184213336918),
  (20326837486834, 20326837486837), (20469778135262, 20469778135265), (20613034465154, 20613034465157), (20756605665456, 20756605665459),
  (20900490931040, 20900490931043), (21044689462625, 21044689462628), (21189200466714, 21189200466717), (21334023155520, 21334023155523),
  (21479156746904, 21479156746907), (21624600464303, 21624600464306), (21770353536669, 21770353536672), (21916415198401, 21916415198404),
  (22062784689285, 22062784689288), (22209461254430, 22209461254433), (22356444144209, 22356444144212), (22503732614193, 22503732614196),
  (22651325925100, 22651325925103), (22799223342730, 22799223342733), (22947424137910, 22947424137913), (23095927586438, 23095927586441),
  (23244732969027, 23244732969030), (23393839571250, 23393839571253), (23543246683484, 23543246683487), (23692953600862, 23692953600865),
  (23842959623215, 23842959623218), (23993264055024, 23993264055027), (24143866205370, 24143866205373), (24294765387880, 24294765387883),
  (24445960920682, 24445960920685), (24597452126354, 24597452126357), (24749238331877, 24749238331880), (24901318868588, 24901318868591),
  (25053693072136, 25053693072139), (25206360282430, 25206360282433), (25359319843602, 25359319843605), (25512571103957, 25512571103960),
  (25666113415931, 25666113415934), (25819946136049, 25819946136052), (25974068624881, 25974068624884), (26128480247002, 26128480247005),
  (26283180370949, 26283180370952), (26438168369181, 26438168369184), (26593443618039, 26593443618042), (26749005497708, 26749005497711),
  (26904853392175, 26904853392178), (27060986689194, 27060986689197), (27217404780246, 27217404780249), (27374107060501, 27374107060504),
  (27531092928784, 27531092928787)
]

private def supportGrid310SharedP20281D6400N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP20281D6400N128[i.val]!⟩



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

private def supportWords_packet2 : Array ℕ := #[447930181628076887033038751671669287334663799262961799588648812106355360731982277665409616645461909609123825317218340336504600583961515652166184775910279239115114861978296831750606492738772598757217309572334390947146584087252823723529752246449732734672445416521695293290238847415829883508860673120860555976936093921253215539724098495638419820936058268015393680871373760175966526104919162752559494649731379351787839,
  1044309027435245630939953903862460776950254084171220720790516014915284335861071226985519494777003653734566956544911869374976829894306277041704769725681583164796233780171963281814503209602972114148747358235499481822046227844609772772730051807772965456551878284063113912466283531431274194938986665944031376093574167773440675133275765070835655989840798435102696783185756785543798262513953877085536789832760532827653833,
  394878216362921946644501861372198535837985048205774833518881640863187076336929242683147148360272009394945376028628394294455738824250355478587525932953461581578316602056578923195596085865973788627215045633977527054536308284811956459294101534110625249833996522623538571800927081749614408945895642677692879774049724632202701813739033521335763225831489832579152122077132793682351206707037385297198249721778009186923387,
  1052123538396046906089554215567469451328984329240019715558165319793632384009254513459338712240135509090274616617051196195224414402366876279625759071038623935458923660542494795502032105535914122516848851270809552826360920047526719598978795812704135748362638361410044550190625659768260221016021169501285510455019727622177503882989712450253428666310333283001875500835312455377589906787018304129151945952685340577281749,
  939297588230918210548235691067223678508628965705433877790467070259211887778277323521109987509774522498249518029014551325454524432881513174002360718685824836232117297039592791862257050012494464681583487795702115428491600751264747366956019611224486231431704638150718186202746447786512146054166517711255395588082627492170979907029236180756477692411894151317738713405210603906298145432408759357979290807907099377971492,
  1039245126758888593444915826794898460801809777609422837767994670204696051499041117752579260150946291496026201607357923030809989764676438252372717372292363843396456844706217463614347289331269463134788979506311438047832881492439946234560346490686051290237916243530627641323355553062529876647917178329551324097809066717646404889424032389794303759933241289484456041096260912541078166774222374076877340348787651611212057,
  886708223801330872287501060997367730171239206496460207148093024347222127134120331330309868731024361910273392385488997361744871475733360962611598403545193674165404238580915855246494805389909427639136906089273749782413834317099398968901070771235110745821408465634122506290861942468041473938741259719141465327547683688135368336175102700987764441726363908129733174516207292786719478801756782637522558882377159773222927,
  693860617432646571699472583721696996933743423806254172366953794447514176907008270076511711541958263589820642380657146946979198168176058378220718402558643776539911656296855627704566487142156038626359204460794102215525724805182690065336422692285378068414373189860631591008489449409471967600701685711147379145869061283172589838080920615301822170685915187805170048072061878903900343533515214268422045125863170593784643,
  990657113745161576777177708696558618296735305762827325324002305166641418527720669127002224016805287020242136580324171453445560663203739497038601151116777466736219546338352112414635918414612828461546606885507036781596421344200644859491629151880853794044333079715017174642325239467050997648969873441136358618567645685537584491441150726896194822494283584162097630467613533479835168475812426992519916665500473623948256,
  745722555030670480909392261493985928036410432681660708135288374008567132458398511484862737845869582126294680570175680789135330396524876188034941978408697628520652361595750471380700313596064901237092897772071221229771467399357871440314749036603993771224350712019019093132292439531720045128316915586487929444750017717772072237293225584796809273691880867371668192317778443518357598717273308375716788365545913298044898,
  387153484350076729052541271235355283561381545321076238158902713773780920435951631568373618066370154318213076946014073833025686200866917734081252323544686473001272024880191105134472895284460298382838583348046451802900954027709360442332663525207581421900161414277493969428360716654800192578077738984579946248224001156260380323446595820914194772551705409130478259738982488424010537526759511703962787604317024346041625,
  872215459466175576867260503409594840265179698857699373894387169067506145641018286264111013200944306583219170225080138292798423510040987784463928506478024515297100120436401608958908160713240313462221471767130929503424885646044369277298241812150071751689064482222253460663342759679730993106827156956610439376396689029453439238891523512304634917552474261855685703143348640564687654503064200940370890501365161184029556,
  677643725530062225342634100095912723298899889361266958528820853582746839002979576655785925385872592681125248308533456683208100692778409035534533179762574696884737316028735931781197655769715506491609348394679002964734357203467725921624790848493879160472829274011354599490157593102191983758778326057813446113705850588717257880967458665772893218484947810544820740185101647075997357823493049297528614967233054993665892,
  487813417738141209786796578233996823028790721783091048942858635621599842763954013824075307179864470187513482806472291008047039293159993350853918660899343610095116616833467048900913151094230437116777977438878413016419956726407721728590283455438003358858234268301826684901493836466324270009521150767266952582503517617552192090796270675687429719563008418862046337930085056677658117650184783013459704149997383663895902,
  745979206017081320345546038603199186847917743142825491956854656695310248217886537001119181905196522136821469712494936163247122987694263826361196242042945544428258105443068602907059059379527944311066958303440863458768886276581219637216026430827809642431719794450452935589097087761558740708142748523486198581654535828192065394694788272350688290459844167751203792018080379634938094137807837614059743119872697224614592,
  713747676842607007719526218375535372891235817777631969976823747374800022540080886634939783511860539072822627997162051973449955122014773646691062699593916358788480143359968897971188953715435656234424727534946209604282139148217562130128484283604773582414885239173210429516457583262344593407512165096805341933795762014941552327950085697303528229600988234264577994127128202289276175684235958447921531512656076216519486,
  564669898614215067017632848623793035771018167240822693547748468624462285807186797178143318340954390185366336301789291650675446579887546665901001779785489669541681502905129927198242340956605574221805825520478743453450790045748244245916552238099883274607657471255956204552815596347824589220088816892611316349731491061391192097549339934770946456191265267558497845218078506692954722922821908780990166506698222284341110,
  641672096971968311169489690345489414448190901757263404899297779051670911094304208382849163420374087368505668129815944207124492737305013792572159232444618418936360620831949123075096897186530715888555731071716245418104142533046504416583598146531518907919413630151153986458046413376001955264744381645505990132074068769966661868933995641072762660031591485206332485605087375774855706190580830024406189413183280807417826,
  584987549014741100367818009192072109528974328216640370979143128550546065915723499786169378373371903123936218616419806615106255455091071914116392520039615075963817053284355030068791701612798246276958958066221327089394685630745781847433525066930275046351646669711905795883256442286935067485795072543149633124005177388129449795272808697641331450872288158059490360625922463778262769306362931235446396389240655145199512,
  1167630154407370896214325049802323722201648116495018990136744515344651830652364562481891831949317863472690877303587828039666206489647185587148957495067271434033864749598250839129689283671136397578978821514605373751794255217534735799680794874069220864631861997227361706922901880625176204756952397445663783327000278821700409780694812576073454930372440831682765758831602472584391856884552698740866442568606771427135563,
  863076261133941272821993717967361098696621187829444777888758558526711898538074041467317028763541183449844382405061158071633967957582831651972258064948142166038675611578016683309452372361110641759996757583686192707101501610765850807767958257086349069597951885187484420907146807954755949609493451199004012751150378332751916594134347551417533302366060003817704064390962382888299660865075696014260015721782017317171239,
  407274533974435929381946429620397082717238316599385380080279420908879136990341364111717313008249830317943230983751233904570440037965644423664663631343773402735590459938645335653616656642519199865068830924573606478249781393392760337984117003723431081490907181891749232139712425948591954045029762994721595821380691840925700905241761133577338877402397318807854820573721157877164780040197080372515251104475164026333469,
  619503178965985636337294578383925018078165557997763153930951815977553541912533944344082538902684614224573905212489301475889991660928324396844269292199307223582118821029711045093309207679809195946744728450473914606695105340732102251572861196292864741044658535301760819102828297957668126950575993301172108880266216211632518074595947488982788684622946734605171364470337773094312410761332176880722103846169599534586003,
  689195589198727226058746956351734372234976535249119562989916158259707897247194046215637225778747531137360675431710281565526824161480029263180785574686742026797858902595023760217747498090925324193480670235078163263836095606089913255122100734000158411908017404565812344735533537523108405933142144048355090047829762350101587598832515048230641322717099867157523255175879669413720125568525617784411262494857983922035985,
  877353767543466346926655076913529780990112563332462017631719717232523128153149463626769835192268493102334644945530388208475605789332132046325000242963569275570081386592688616312512257308648876636886747144662839197231153770593423744369551547604296575726976851574360199229078041227994264966912914864177042906612946542408886102246619634008499532310978061462415070496835614653341340364272593549505535823246104558550820,
  707129760688856853468106541757429153008476944464953067555392761480681913151262353587760312153967648370127280144132098431595319301916252448374835712659779830113570741480883492881384029361956596604118347827148144915841951795669898182700475914631377893408864813533108185091987986706860853600784552704196938247522324755860313502858379108065678446537561776945766260201476643408559444017958293391959292313281684624956945,
  1103445581391598378488052588440448612517366206233448467965544392848010086517547335778485988040493253183978956509092114068141191410107140024252439160941440243965684932807212351759211144084715822238329359963528060743227302536127781142509348421776362414696273574684683311151748726987708117088530333293445682682007575130448981940246388250146942205408917948836233576622269439676635630885665351833623326586840608852999528,
  623499829097626920176944327888988531045017410536958703703690421154579824861527177824008802099882133845030461277308394762659871809441978957705181279030110744061101933603797924696056761196902877894183807632253442203815449204484112946753753139592943977591672936880527214146954181052682383446631745724346007099376048400477047948602974277387303805787848648899680639063905867375603631169317642945889721027245966721259177,
  581192352524600400824974919298168875735874264939649186326308318281193567285319076441412571401649488203215623792589448340596374160136031213461968675665982219368733933180894837661626328571871081382477335432237399973765555284431467514518722876419716619817022554620656443125634627276468374027734962017212960373035214415958515904734585332155283550220526711027630556196900943191911909528682466769096793224121810799775891,
  912615144614650700311022364528982163426944755074003774370487042501020327568063642949909207740188782913080279054828327486500184047890695995466586299423340431777076114295737348171924541628065900775028519913252157636353332264589334252890923868310962315855089817925287332674209814159308759146836092759746009493844993596290821358098130688733332846651908571718639636189476948627031596000549503222098102925860404868081114,
  417581076125962546836570419095230077518545901500245577843215453964626491544638610793878142450575269827859437806345216423241372162661440331544425445698907982961431839428651040677220949309077591340984888437993097374242385495749203468261222246856978419989776954601837894131085089593311594014150986723188242835891552988346421037684670454187161487566446893028817096583410591449422409642059145344014518692729371518575928,
  696996613944135843855414592595725728561292784667245894443160926880937725263341066314459659180872054188506335705488422639408553971188241722236793408212971207301517994085734618166247256393244864286280133016075750512878124016160401678581699189695036367823011116706440746161910158261217072034884893651939588915883058584160535943430905037332986926521712091199517694591700606428104203830588226182853849400585231063221709,
  660908487740855824089085185996796227104679722506703324341618699907503438528163283963129820291282514241082168532826381653855625315386063427677344140023367167685683668903811746153879195102901952770947072653658576397149655079955462808834482009573968567177732018009417349509785217109580738306554226528026108068829122121253604854307606104957464778228764211434208437266425728334253898859477150526685795632440165835728363,
  451593914213377454550806864363295895628609404707539317507778596359050617164645577882780948967558388005926772576386936297107887188699318364576980728934598174460367877946084595532843738696864896453913526860491570395156923751445345541435353873583267639451650534043006581269421494740053194825457336880347022078249948947398843101780473664477191287612342954911987681760426466950949600206367555921025717042288087520028565,
  1037801325526068609868967203986490404221412896927216789989149423235917214724169878186715291123150776114984806123079872519356373022828176028064705102862989937915231091301320083070087033992686760479793318791337644495221833041616029210788144055317525219149262540539759971402197519592362001874329088000541993947786856602879740391091424647984417343609958927656387625283289197967096679582120664193001643137563929250109490,
  1054552173311802254152810115656344707110739960630775046179687726485426996312750880566714378115391224314338983518812339474961835145032019800924661195910856870718084501632975348090113058358076111154951148732038575331542939154437350402444965793268847369249443172616989247657998824328111146162642308754902284963560582784240676518327076101675636981185355365215616466056476939597579815640477311763442727946607131197224916,
  582743111152430014388453248131375718703501456382490640103552493015299229417759483720666454321458168009384497448116409385539528655429046702443192727654069752674653690827080177982933570140464387371478763782224442362192563875795355616931993633684816081711937580294172071181472118304810898871548256033846415392669583389957237211583770785561914690759712791183073251813178538599472850770775537594844885481275548623903610,
  1034834817600399794400325027814069933464664030856021352111709418317223927279208947775089370440345228419456131097447837139177082865917649951504907342291919028795086772364098217661920893194408556053304977136572655313768346901680878208016433283700221587488883289055142915568273040544676146025432320234529453076060314120152944796307242305713049940639380496540849556852271885991315493849409879838057439427050288723492760,
  1034176047048434940503290490064470351584545849491342146913599160616759990884465498369261904799287412953440073556784789749194384046773962781781364218853488377696602018775549189340991722845128382320352427204922582116929532033915131777146356406040698419752137979171911861896314646785958908664221202605327863079651594639317348695188466335898287404047589151033024841961174769718881974332340666091297397655590958848317680,
  796058764047638217246624681888236137755634709766516344859079429603904188870371072334728674464978131241961833375335926521168540591255628356711940485123342462479507051561344973937805091724208458458015783744157144640790491592957780471247804722037092143857153468237173459427350665017748504173814898052158613256043815702925428305224145423817701268634347959303607630685154508932024718478937881999130018617700263304908899,
  1098995730777505936458053940719061495629032204411819778107103568368218263866653036008207604821348359695565470303346153712058994057545513991165258020395536943032772473395597162170782747557467058191267831011299179253835402370749636945580318412536280093602314303128958555793333921861679707358545704893179946428952180072929648088491760337065699554378109290467424359439245301668396321983033501113115590791128467381009067,
  768550490091833143344230367402436933662183643596276544231591162365736237945680665178900559822810662768278878675787085034866132839984496107731621209286198265271982678254456828128760029496909865990729054461805975931092862079193469656725279293983146693108657326244930019767015359928664404479894789699625586669238351365063815035132332714301605290085764437569705935680771026746363101267505819405036823115426514922609314,
  824190243081363644007686572374842180455721208524135772389979795047042745132351784547476837613290389179354772369240477394026407909753485694063879798356784989530436368176543331946934926250595164315220936193350449156417206036126442418820876855400572310640147975694096296750539309998857731289785425416337107949294673151420382454324326576845515099645661452068414002558987240488637518262806127526956757318082500815477819,
  1087626686862168386195679265494913695746597413541598700548658860850302915639453607564085687525217064597883731707768089271632281624851060363051300306075502459742813058684939133526387751548533597880876155284333752245441842114997455333079607928121985410608229433612835912517127851954704360446375292300139207340094090698690508729107983798292371410904580832166878924905114902265090305773001804370020978743475501881266688,
  857640601342127066726070924449634665167755994428462607707679082894163161388256375972851469580172124142939662229036513922933446967959039358585144822830985256917999517916896101540890764391842174685265404632800541327290805582543076041571779738362634065683478240756230591213108282837015500941600457775458329011223205264843881474468255394303359398546689663384185392239558363258084031384566976467628244646017938963346887,
  517621983743939202244325835273138629810570785071337093388517904926003057418908252718263201712684875610601155200282008292962288928638254517750205351147599946877320614603811006834534351518663409022935343517612839578545510953163593427426879219228891810982624161872899805297931931180645671137276105757663113893121227882109584754567400197884840428661687865372770599201739353380708077951715950391203937004777988320938481,
  1086320732700753276797768253954192757530351281353245144468188100311282533636955154842579390497586851560257256687924236783262270940195501159487375993175936055499052869775624900299736441626051341722888016458030920421659956753979026621948362165656822954879129788303187740585096320787487759839578547686822247544992552564727394201552923286108909472965732865709062573625090798578866200521520696060726431264777587675878432,
  1094876979818263323235921335257120554273983981627037285933641881591911163295178300784526137350766301830368020756300071217152870275588536125500043200198558026986545926990479293384553439708928564399657678757427041243100206010925059861037695219562174501156069627303432099002896160909002338966587749583111622246333880217454907340957243127229549368359332176148934014710611319397884957266338585416510819914955835195020384,
  393211901916054987747386878437734443538787209209217322598299204043293702563664008176423148940964268527491540919067898591552671936903507413013264978523686826128843661039254520294395359801044368001525985026334160152400691317456879089814920300210846923471032788716855649949826656602782350]

private def model_packet2 : ClippedChartReplay 128 779 30 4 where
  core := ⟨⟨(180209840917/156869300000:ℚ),(1844463958317/784346500000:ℚ),(877/1250:ℚ),(612588552699/2500000000000:ℚ),(21287524837/125000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP20281D6400N128 (by decide) (20281/13881:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000012387/10000000000000:ℚ),(1570483/100000000:ℚ),(1570483/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1947626653041/2000000000000:ℚ),(12045153/100000000:ℚ),(24333/1562500:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000003041/2000000000000:ℚ),(3403909/50000000:ℚ),(1570483/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1947626653041/2000000000000:ℚ),(6753293/100000000:ℚ),(12045153/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003041/2000000000000:ℚ),(3403909/50000000:ℚ),(3403909/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1646085523041/2000000000000:ℚ),(21099633/50000000:ℚ),(3177447/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003041/2000000000000:ℚ),(1570483/100000000:ℚ),(3403909/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1947626653041/2000000000000:ℚ),(12045153/100000000:ℚ),(6753293/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1646085523041/2000000000000:ℚ),(3177447/50000000:ℚ),(21099633/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1646085523041/2000000000000:ℚ),(36339/156250:ℚ),(21099633/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3581345337843/5000000000000:ℚ),(14874937/50000000:ℚ),(1606361/4000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1454370519759/2500000000000:ℚ),(3160511/6250000:ℚ),(1119867/3125000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3321116562843/5000000000000:ℚ),(1606361/4000000:ℚ),(1606361/4000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003041/2000000000000:ℚ),(12251771/50000000:ℚ),(3403909/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2000000003041/2000000000000:ℚ),(3403909/50000000:ℚ),(12251771/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000002699/2500000000000:ℚ),(12251771/50000000:ℚ),(12251771/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(547695263623/625000000000:ℚ),(15772667/50000000:ℚ),(3177447/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1791258604507/2500000000000:ℚ),(26426599/50000000:ℚ),(1364291/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3153169837843/5000000000000:ℚ),(3160511/6250000:ℚ),(814331/3125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(130285317643/250000000000:ℚ),(45612897/100000000:ℚ),(45612897/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1646085523041/2000000000000:ℚ),(21099633/50000000:ℚ),(1461433/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(799779726397/1000000000000:ℚ),(10489603/25000000:ℚ),(2249671/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(547695263623/625000000000:ℚ),(15772667/50000000:ℚ),(1461433/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3582517211167/5000000000000:ℚ),(26426599/50000000:ℚ),(1247637/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(852914091397/1000000000000:ℚ),(31331539/100000000:ℚ),(2249671/20000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3487325736167/5000000000000:ℚ),(26292643/50000000:ℚ),(9666691/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3581345337843/5000000000000:ℚ),(1606361/4000000:ℚ),(14874937/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1454370519759/2500000000000:ℚ),(1119867/3125000:ℚ),(3160511/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1920787054507/2500000000000:ℚ),(14874937/50000000:ℚ),(14874937/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(3153169837843/5000000000000:ℚ),(814331/3125000:ℚ),(3160511/6250000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(62350852459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(62350852459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]















































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25401D8000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114246994619, 10114246994622), (10228901884192, 10228901884195), (10343962970547, 10343962970550),
  (10459428575513, 10459428575516), (10575297040539, 10575297040542), (10691566726312, 10691566726315), (10808236012397, 10808236012400),
  (10925303296879, 10925303296882), (11042766996016, 11042766996019), (11160625543901, 11160625543904), (11278877392137, 11278877392140),
  (11397521009511, 11397521009514), (11516554881685, 11516554881688), (11635977510893, 11635977510896), (11755787415637, 11755787415640),
  (11875983130408, 11875983130411), (11996563205394, 11996563205397), (12117526206209, 12117526206212), (12238870713625, 12238870713628),
  (12360595323307, 12360595323310), (12482698645558, 12482698645561), (12605179305071, 12605179305074), (12728035940681, 12728035940684),
  (12851267205131, 12851267205134), (12974871764835, 12974871764838), (13098848299653, 13098848299656), (13223195502671, 13223195502674),
  (13347912079979, 13347912079982), (13472996750463, 13472996750466), (13598448245594, 13598448245597), (13724265309231, 13724265309234),
  (13850446697415, 13850446697418), (13976991178184, 13976991178187), (14103897531376, 14103897531379), (14231164548447, 14231164548450),
  (14358791032291, 14358791032294), (14486775797059, 14486775797062), (14615117667989, 14615117667992), (14743815481234, 14743815481237),
  (14872868083697, 14872868083700), (15002274332864, 15002274332867), (15132033096654, 15132033096657), (15262143253252, 15262143253255),
  (15392603690964, 15392603690967), (15523413308065, 15523413308068), (15654571012649, 15654571012652), (15786075722492, 15786075722495),
  (15917926364907, 15917926364910), (16050121876606, 16050121876609), (16182661203566, 16182661203569), (16315543300898, 16315543300901),
  (16448767132714, 16448767132717), (16582331672003, 16582331672006), (16716235900504, 16716235900507), (16850478808585, 16850478808588),
  (16985059395121, 16985059395124), (17119976667380, 17119976667383), (17255229640906, 17255229640909), (17390817339402, 17390817339405),
  (17526738794627, 17526738794630), (17662993046279, 17662993046282), (17799579141893, 17799579141896), (17936496136735, 17936496136738),
  (18073743093698, 18073743093701), (18211319083203, 18211319083206), (18349223183096, 18349223183099), (18487454478556, 18487454478559),
  (18626012061996, 18626012061999), (18764895032968, 18764895032971), (18904102498074, 18904102498077), (19043633570874, 19043633570877),
  (19183487371797, 19183487371800), (19323663028052, 19323663028055), (19464159673547, 19464159673550), (19604976448799, 19604976448802),
  (19746112500855, 19746112500858), (19887566983209, 19887566983212), (20029339055723, 20029339055726), (20171427884546, 20171427884549),
  (20313832642041, 20313832642044), (20456552506705, 20456552506708), (20599586663096, 20599586663099), (20742934301759, 20742934301762),
  (20886594619157, 20886594619160), (21030566817595, 21030566817598), (21174850105153, 21174850105156), (21319443695617, 21319443695620),
  (21464346808412, 21464346808415), (21609558668534, 21609558668537), (21755078506488, 21755078506491), (21900905558220, 21900905558223),
  (22047039065056, 22047039065059), (22193478273637, 22193478273640), (22340222435864, 22340222435867), (22487270808831, 22487270808834),
  (22634622654769, 22634622654772), (22782277240989, 22782277240992), (22930233839819, 22930233839822), (23078491728556, 23078491728559),
  (23227050189403, 23227050189406), (23375908509418, 23375908509421), (23525065980458, 23525065980461), (23674521899129, 23674521899132),
  (23824275566729, 23824275566732), (23974326289203, 23974326289206), (24124673377084, 24124673377087), (24275316145453, 24275316145456),
  (24426253913881, 24426253913884), (24577486006385, 24577486006388), (24729011751380, 24729011751383), (24880830481631, 24880830481634),
  (25032941534208, 25032941534211), (25185344250438, 25185344250441), (25338037975864, 25338037975867), (25491022060196, 25491022060199),
  (25644295857272, 25644295857275), (25797858725012, 25797858725015), (25951710025375, 25951710025378), (26105849124321, 26105849124324),
  (26260275391766, 26260275391769), (26414988201544, 26414988201547), (26569986931364, 26569986931367), (26725270962775, 26725270962778),
  (26880839681123, 26880839681126), (27036692475514, 27036692475517), (27192828738778, 27192828738781), (27349247867430, 27349247867433),
  (27505949261632, 27505949261635)
]

private def supportGrid310SharedP25401D8000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25401D8000N128[i.val]!⟩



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

private def supportWords_packet3 : Array ℕ := #[1015133006657375135382198591946754421078274126353859340938161464320421907751057288613656334027394542328186528555105451111265529424033923939362913520889949471376887728959315351544399344836042490201791769029156445839278846475170211252986138459343447392802460217464384883838706337101298946048436380341157793920717258661290023125075725551940586509508611239878890909729401279742109406264801798210617747683621213051724140,
  351073640319871527580995468153451928889488666101674534069384992469210272557473752914919509914087936289837641798157436978414489305989203424915493934261623041991525907948126700967406367345534586166025698808746110351505895570928598555199932521646407966866487194804971858396682786291458019793131175734010148624998920319684501730899864455299432766949447409375584142810203531923514741083822974381299842261758069341173994,
  907240345671092377253663977013470690407589676535582624059992146325668367071385416480185539234725184928997820920738127523223285447798668588173775539527219613858759038569078078039910138524322758052234066790086886036216834610765447519830665784555324425138200882864348097438861487552699218277980236049691910031048837910344135433001885570249128295336444020164141939373365954601260196707391649270606561816734255306405858,
  457619583733293841167740339099007517411407600502241698246653842683785489959675708531190531366115726453807598526529430588891727519925030903843442275709092887601991934393219737861642038711661736463731589041273572869656926370231745424831866420907706427374068267210036233050548086680845124744626904540397225299354165517435603715616532076612092389470982132682622548030781867303913926299559028097836223571247145974154073,
  840156367378822713948059743619549591509784486089594847552520598874203330734003291910159539268643112381494209342761903148549756340635025616901674938263318084137418939528721378558534186403262355048031482411071609170741965521198916868111100978616562595840205316615557747400924671115578506618762765214848402390031862317762800181605509745405020334340581553729727581930496505296950969100393367567408148021150627141510035,
  1021144146462280048708569548769653409372017574833745051844579523349459240055672214256631954532297870169312106232836821819932046577642429920340732576219828462688116120172762499781125932988199704387320380862404081061371965909794551419403461982318358263797887247022531908516843438171893520322087939667980831908822803932114033639688757864497409441122429085750461089601298527024266826034178224506930500940653228796410854,
  505505599778402648339973846934569410099387281418222348171222271833877586197033442907512594750670541306758778123436141940583780018079106291336549088456129532583045901163859371624890433898312221565173847386480041714320613747538720388329856009353078788448483511059063774249155318635525747689052202294058399142981824030539699257390600463795517435684182655539974918043753096602437296866033866909280800230320179969029600,
  554685903985173453863565235900999575118533346152924208277854972926813039067679507696245576276949731166300051589885482908774217223014453797706215288642552319476058671921473716022163155703306131968954796051198006786882179481557717514203217304325637029771242653547982468675832136905838058706995037640833993021768676493197964322745175311103163163643322997468560058892419484244105520067850626866227836640455317950293934,
  1165639901938995926478929063131820606028279061956451040520667954209672556010384425831570400379626581253535912021813479302329698627093607735828349674425321852721906590918294986054533769390327186150129111859237742214262195818351024883827079147974650080645080278004333730406992192955359790989273050761363138445115778558408881650219020548159444652194847067918773242206708094319889290818310862693225739984890129295609990,
  1043621535197091636911803526899179597342904291506669249281856158304188714802152814071235813379276737196975890261955449215485829845010333002927182464088034047206418026734879587781287634524684108978745109953245042504191921478588635721105572363927635925231491531136266835828133231076162948989906292976769813524634484035093217249271662442891025195294951810045636024617997167140668758507956763252803950972831595160992943,
  861045479256534079608402806397430560396245961814902704573374441490440766138342990042322020737426679385411034948579126297977730115430654163348326395208200412795471475391974853577885609843898757772236838990318828012353782006190375481386129522692032111701885186213863835619658463882699474004689105378727753619337870173020606593485119173861445471496557161371256119201581697398403192423735284180097990229574597811303402,
  872152639559954282720886805172659085048700743026314267274777076621485506773440641553377337173814109894754227864909543255428930780764269000301652669307394358829000052948182095487980841348381893525934096856672451875744898642082256988708467388854701153516632750647655034014533110554752444019174964181386179483441900298542172238538647746751195670644294555016115653826538223166766345952812538606995774552107439766399022,
  1054584562850133873594027008376673568676666829831181230360077105479554441701965305786719688398446166006742348363997605923505598205817434463523474129094714491034138377065694855660869884863661602735971244398997719543851701954815367250567266257870584076554392302900546349530309903982010564115392476829435460052318728229465828406182970994575813505398605277649742515129020105422178183040064103046516687431630400505900519,
  692722948363940407798911001303936598130670156535450047265430431521611260300862346225324355462593493405583019714196569173515381364319919892857001214563119591061891481020530173408309296699359592120543108470245963102913773554124040922018630988886142382060120751010592849709283420369846549465526901199148326709601943163413841161655533430809203080027495663948788246818557560573675800767641888589336516890796576924071402,
  966509578627551766609954485506969533171235954926219028337303549156434935773353176298397299505160912091494092388054595335311720465276596389735882743066944247934076938689622401833829649019972032353623438717118101675143589681997677815643609736204684987400231302735249582631011211559342115393252931127507317846157865448564335215804704417271064030215495767993277831212219162801982769060321610578132458176953638556339626,
  521672244071780503999522199734968640369348111306553125472433362081170509432118994053838420331871203238713224464857308654461782062447908549187936357333434177514836100069964385720068907056086143248143773166400372640211903022625563664420379253289211010111191432953582808745413257548113175811820925252324845741488109670715975358066008065531858909596532427285708671220940212898454889254140860892755568734901835149839185,
  662528658956523884454571887959714468784009812869396989243270278157418423539153259764138625284769253640127091768263848786951672247059178456901356316551548898526238092134671368150394602391511392849570414016579567357303503802857599654386857538069069321450153692607908970352860807523194662063555576273817967284833180146881685704207689719399429240282190245709241370694976799816585505801464459457780291426651444169759568,
  559323022210604780834575566041422657694143042837286758708357538701400877822715108308027361670288703954485474155974300076677129048329498538623179605609453030614067417580863708290203225898078623901942376633613536226282160939954426246543192293223258099676552061948139313589262154313272502422868251396213607313097579999961911746812861993628884530152974919828365252865381487002664110325673342095574029481139635491726580,
  980027237714388299218286362278820229743120377865878670363648369457079675569337896727510339379016875883380064226569800105698698553532448248122258442605011826392021257340060691801062869455120559539116840980543006914088183597725540334004937150333070163406476897778942155393257927557462241027979294996762975324766306552511691383023330896581068065352134121481574452745049636191910661741233319173946595244306091230720948,
  564840455898538983524675428255185770260208491427556417664164389417537908651799653598113913756906958570659659871686333247724108627965206822489032206487779315992664822684473656616465310646790072316042171026037885717553690147019054631115495717849217780693052224066856058242038494108645218226338685859339599253367285383456122805758195596496784460674647946092733713977786400880681660931331219650692933412058490394356302,
  917152231879859474367643262990835620552544966363760610145443202129879070912150286435098269585314878931666937749057982031851352222103974823347779222681228091784178179079743554697938038154982000230025805438398413357856081261363202377665013216224965542486059641767619806728344205975635716545209549447653681785049869094949048640734743521151775630490310083343455347472232614610013047529139071461326952164656632060687246,
  419928231538164855596851054431462095266685554997649305094026910740535324121680131357796387434752001907843037244591098306606581707017000355053245577289724819156427954152193047376968352017588544419749362034752755604573778990932099997367843103491429557067596445218749124691976645619013745810408604112793197028809320650659514854328220500281439807429310230174943249282121764393808312478519956413040769959933833693918360,
  410429206517516460735733501906328138903831595126350972422452842239416889136705667159935203851520639530772171682387769020308111128424098006494734266866484041921740518119079396509038246561074886133606391937255654868647840088372944442481815753928731328625106273839030744059502765742029768446230969974070801433628462692103250798502193089099293514282206543670598114887700852506829730735230680002719143344286094802169540,
  782212895053017191578512263945770101761258900589253170223161365770151861696502092583827655768088694517817117237691148431518574076433208100741181187194912951497515013791231702666536325908390662545430392328401812494626379034823405884464396152002914225529589691674618476497785071343578598483439920394883900905880506657005420187883407900743735696594514574772927126042419138868878963731995314776974736169743704733678666,
  1057989679755846953889404412660674514223553182557170131886960170709214580769085860546143385656545041147214864197932995756505500168686327660377410621206137112072885132061189273231533573702778775802738311295388816372541673562122055020337354232413751646080512652233538191634020271722195828222472481121431545298931831719098176286007122505796797222230679669197319731892765240887323502683191740570180018032422615725861283,
  654788437941580286294942571486688361857231656004303269752020247418134775659963644362554260633561184979587228107674426594043253964158599804844312909471266537208626099962073977398274721070168619322715434012566667672684134263967248368073665561841745935296487829816307208249534003699143035729597939571633627734002756279830140947957803653287918841956831272084741419695807280802980022689335125966677313177331748674135085,
  641785123334948169999658972881005422440655631309269646885802884429979346920586313361529280169482103904501017790014016574235531351783168257451975523798068656543285139040117913224269026959466270612951233527449885075836405628478001393020611390712446071387049712119519332239828610884921895895492175488298188816988958847095901138402727990448946095287153335125426503875833802254280679933342897908179044011018828929538459,
  1033853610028303502450490290791448961046673166898576354794672900624046588179236852644769547643911770342201069653582200999285891143803971210156205371797509099582127128612475433069145918434155330554564671436482996805695553699430917102399458161463368909517693684029995536600577802981748155300161921910570181312173865581845375409972665201624190451414163409061172741909572352036265674165594269374287257841392102541930567,
  909207258144775962073593643256666534939062332666167518245972419454158100673009289314638901456683274961916966958896737463170841579245893451098065571196012319639875598113846250366159643806890297395987293199700791664704530625324102031255892640303562099348776580932874632312239614659077946400357164788249926899075509720681465547584012162126153006227397477494736544610915054029928270624371996986885423818738292825100370,
  754170801470105853749255720068724577923109876140857308324019292550676750728184767700063952107991492143067454355666372779842249265347976184356131178803932781778664081502945590301272023477973921405042364901263044057662509579689996949842672244377515690235279927968797866364294364338137303771572410761227440190372503856610243410196325133289299486628157291733036314060596247574029999536324657173852754993716862727227859,
  461924048882206286745390962040387674816437621748190647269127366448837226835766701879709572099511265557469235553473286652342818625157724749954179092236584838352543737809659447875428430886115051491253808538795290054106006220854044589444994587484130300417920610490664083610507056979456728251796899526899015963863336663629452522605561010673158315181248369245613648122218375587742715393184576290268133971211547382539690,
  1092399256840230613747310819900041005295319270132426280484182485378416735395534422874324044312683083871999985231585763955755906647516682716606534167309531301454611631032463943640183476524710939988420088713018584849173133099474884182505394906013360319726534608810692744189940547150433184183435356122467361985774624724727431642543959351611456518282230587135493969233523654833499038052847655459605507288764544147264040,
  1110203710092470015906161986434309965735350289041679873838556310027274693489640911945564394677211501057482763482833260607936684741438181150962135548791111173212122018571663159848336274824789397725809033549886979782175796986193322603955700584883917088594201248834627362646448347575443334982574642204174089858580438706478167802846356323156782332064402402753960470674237501004151067960325958989103279043492638237282585,
  865938098498044960962039329088001185101917653651248122505368152673140882616441006978474722257033670127812490042246079453592130313037223070412967106351529802388073543725593001477444987460479636628623939460780364321945343471673066159481399885417270397312250703582040046687948462265983626233298161538808649005601356630739841206828119101724097702587148622830218045267515702831987061079605773826434017720967660026912685,
  1083840503525996752497484234944492806609990650461782507941119208138050394702888758957498089034699885598829093334264133538315463782625751750501205667433030049147497518588649776351909956793406619149502771256325257054207496282040330642486962047291077850006181701551556648577824423283110486110247609223087053685309894109877742873533974857214004123159519907057922429107204353980713264028260454654007804603038342125579437,
  586130749102562506356467820369645341931362936467478514102398873006744488632888561324400621605808236401734408248443171195133500193479180726845151619362104785306709373739861685656464039555695504113890614343809603119967980840083710285421244612270222409021028956760045945107768913296975574153845224816308164600598025021699149986130575848631497528243269202887593580385890892181165488090347959089361398037814831835828749,
  873544335247089570520890357413197168112911725499714570249130429190170442932883601268830169772121136266619668935359982742673728510456469354406620628739413276802837948605229258453390054498501725142960635094504757095198004281217107855142710404685536741824969483234938307578018771499683935438319373580152855437821414549018355680120350054992425458087320133568077035641004494476674561201185297374050904106868087781796922,
  803434819569976121415003382869503764029578595101849236381821803709441723721750616625684296644689257907103958614591929743807642280606601705053652626648161631760200162053528862200546880534481641582221909484861161504226110804905495012683509082638690226866986930931120470027475014777678030765553426424110324913867967178293005095076661079041312372642636351376694664184794675499115160934302880100043149952237037683619666,
  613866366838521152376457296319181995939171539123436436796668665891400666888534164465783073935179361373756200330168994699235497763416123226500505695389308643971070528790873331418211054179757158215695059289178360247951786293655986873353513624321614854541468701161801746957932929233398150442300440789188006403664173998020386598718295107458852989345076623824491824384630245936994608427492865704078726431607444949273079,
  870764671401354195192341671736008829103045677719586215981997195879793462618608666132550020501526950649607134466327352477705875087992728616557776664927320467940427844563200098425050794811108974895490733035819468742061052072763512500329439709086652937109258072538200938836952368841086366149942829488763063973714403961006315739838348194381853056490837234460595886746101846174575729706996833271776382586893859045614775,
  818934030054975997686047500952770763840405112844465624489203326782954301256555885134947620666925142074965306569271780924978370778166835194256983290413161296633724813397209490066714007777284215454599380805438225973429533939915858037619056739605049046600735100776646808139134680972858568062991571543840125544798791987254020163115368161578776007263892936221191801564019158869422603457473618301745594095094488618421542,
  1091990709373760824984261279391912513402004685573858214505204045890149417317875398229084881811909541049727226263608384420267230353406530504479906928557616738419294816781053006184685014513261746373991522296906288383980106910831813430281130337773101745615919534660914708561490409884232330402316949555580463392338763030007990668252287669834104277196798079239705211292694167217903811776298678937120587474896607270515033,
  833475010797015585211258109349060782542527696664027438356377507035497294211846014503231029647455736392741003387421379484766980127603197324785009154856855093020017955078216688825065229687186051962273469847108288894809601180348635861003156167761030880613889529786828734717479586522946751901370803575833622549200439662651046047965994849354754521891212892714885120935577976235467659037064630617059087681202333298191522,
  853193275636510343410970214819773494467010193898759797155047353917612112781487457591291326591555563910324242005806964928272120278934560153511341058508240613266441638538822989410905881407128485913711767981144794960726111434314745275774896377573374111176395494998055946544313875636947791548108314608496407248977163742353323717653084822061310758991510499668901873865474343325556949953200285326545764369909173985367137,
  717417485832106539660760512827334403048702900423097313116958285232233137969057080002072561188888529204995662553602698911987092111303186217061785339116099766541440564582525616301127540154367637160325599252828696412790941947833689824216186514292505051497889447580296371880996665374145306407075368244141501353658336474697431190468967545563232147299238300690415437794766360042421497148803180144646118644887684953216883,
  660309355948804514375561122320957506215262520132141179038426582616109201068158118743628455552575771102624646153907711447834377159965952163991691981749704521076734351022392950873120114520081625529846501477124971046767158146357057166115136899260975406524348617970596278009669086860974435318763551018019630473000284095828052010328312753783984883611623730545736493963800070837608218827644947886614825046108167486201331,
  353655689911993370506214085547042757491580592633194453803527474822817283275599109132786107650284453694120784695931765596443854683170387806986475600741508912912842071399114350503016072054430569964035026619816239023523337197072957712901869328867573636177174158832694724213796236139219404076209561114049379905671279782623191941549230134143279753729196930594732954286188397505258220267042553576228676002898037476998682,
  2353907692904320455079818658957893165532988511915857581661583313624732748235961927608353854434395181929624790733342750816317489244318111841693419942695425031136367302077785961870760153395476896217983166659460445208548675752257866821446947133323670257157993590852620152929154488571864226907355752546029359676434108599621895780531150467808]

private def model_packet3 : ClippedChartReplay 128 765 29 4 where
  core := ⟨⟨(72354410759/62871100000:ℚ),(737480780559/314355500000:ℚ),(877/1250:ℚ),(19101566763/78125000000:ℚ),(1698710850517/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25401D8000N128 (by decide) (25401/17401:ℚ) supportWords_packet3[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010439/10000000000000:ℚ),(1553997/100000000:ℚ),(1553997/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2434849541239/2500000000000:ℚ),(11978071/100000000:ℚ),(770531/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000453/400000000000:ℚ),(3383017/50000000:ℚ),(1553997/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9739398161489/10000000000000:ℚ),(1678061/25000000:ℚ),(11978071/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000453/400000000000:ℚ),(3383017/50000000:ℚ),(3383017/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1646320576533/2000000000000:ℚ),(42133977/100000000:ℚ),(6317187/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000453/400000000000:ℚ),(1553997/100000000:ℚ),(3383017/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9739398161489/10000000000000:ℚ),(11978071/100000000:ℚ),(1678061/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1646320576533/2000000000000:ℚ),(6317187/100000000:ℚ),(42133977/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4115801439531/5000000000000:ℚ),(23210031/100000000:ℚ),(42133977/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1433029426533/2000000000000:ℚ),(7419351/25000000:ℚ),(320823/800000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1454329282729/2500000000000:ℚ),(25264173/50000000:ℚ),(17891531/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1328774716533/2000000000000:ℚ),(320823/800000:ℚ),(320823/800000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(312500001427/312500000000:ℚ),(3383017/50000000:ℚ),(4890001/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(312500001427/312500000000:ℚ),(4890001/20000000:ℚ),(4890001/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1753026416533/2000000000000:ℚ),(31463393/100000000:ℚ),(6317187/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(55973004263/78125000000:ℚ),(660057/1250000:ℚ),(5424193/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3153432943651/5000000000000:ℚ),(25264173/50000000:ℚ),(25992087/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(651224121761/1250000000000:ℚ),(11393509/25000000:ℚ),(11393509/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8231602861489/10000000000000:ℚ),(42133977/100000000:ℚ),(1446417/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3999999797273/5000000000000:ℚ),(5236909/12500000:ℚ),(5593979/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8765132066283/10000000000000:ℚ),(31463393/100000000:ℚ),(1446417/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(55973004291/78125000000:ℚ),(660057/1250000:ℚ),(1234701/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8532179286489/10000000000000:ℚ),(15625839/50000000:ℚ),(5593979/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1743749238979/2500000000000:ℚ),(52538867/100000000:ℚ),(2403421/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1433029426533/2000000000000:ℚ),(320823/800000:ℚ),(7419351/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1537284136533/2000000000000:ℚ),(7419351/25000000:ℚ),(7419351/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1454329282729/2500000000000:ℚ),(17891531/50000000:ℚ),(25264173/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(3153432943651/5000000000000:ℚ),(25992087/100000000:ℚ),(25264173/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(123631270017/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(123631270017/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]










































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP101803D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228694025422, 10228694025425), (10459006738314, 10459006738317), (10690924809169, 10690924809172),
  (10924435216263, 10924435216266), (11159525234109, 11159525234112), (11396182422505, 11396182422508), (11634394616144, 11634394616147),
  (11874149914734, 11874149914737), (12115436673620, 12115436673623), (12358243494848, 12358243494851), (12602559218669, 12602559218672),
  (12848372915436, 12848372915439), (13095673877890, 13095673877893), (13344451613792, 13344451613795), (13594695838900, 13594695838903),
  (13846396470253, 13846396470256), (14099543619760, 14099543619763), (14354127588064, 14354127588067), (14610138858681, 14610138858684),
  (14867568092379, 14867568092382), (15126406121799, 15126406121802), (15386643946309, 15386643946312), (15648272727052, 15648272727055),
  (15911283782217, 15911283782220), (16175668582485, 16175668582488), (16441418746665, 16441418746668), (16708526037500, 16708526037503),
  (16976982357633, 16976982357636), (17246779745740, 17246779745743), (17517910372793, 17517910372796), (17790366538481, 17790366538484),
  (18064140667757, 18064140667760), (18339225307510, 18339225307513), (18615613123364, 18615613123367), (18893296896594, 18893296896597),
  (19172269521146, 19172269521149), (19452524000768, 19452524000771), (19734053446240, 19734053446243), (20016851072703, 20016851072706),
  (20300910197075, 20300910197078), (20586224235559, 20586224235562), (20872786701236, 20872786701239), (21160591201734, 21160591201737),
  (21449631436982, 21449631436985), (21739901197027, 21739901197030), (22031394359931, 22031394359934), (22324104889737, 22324104889740),
  (22618026834488, 22618026834491), (22913154324324, 22913154324327), (23209481569627, 23209481569630), (23507002859231, 23507002859234),
  (23805712558685, 23805712558688), (24105605108565, 24105605108568), (24406675022844, 24406675022847), (24708916887310, 24708916887313),
  (25012325358022, 25012325358025), (25316895159827, 25316895159830), (25622621084907, 25622621084910), (25929497991376, 25929497991379),
  (26237520801913, 26237520801916), (26546684502438, 26546684502441), (26856984140822, 26856984140825), (27168414825638, 27168414825641),
  (27480971724941, 27480971724944)
]

private def supportGrid310SharedP101803D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP101803D32000N64[i.val]!⟩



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

private def supportWords_packet4 : Array ℕ := #[969116284329946412945331934968469013691045969563833262702254887688364023767491202159760310684751689155732807656389225577242541727692036689448055610718377160417393789125553033225836718320135136843671435968953013034200368682432275652541024130949147374962310918741127103695634370452033932413557050381058699972317696137526578455562056993648166309739023840179363187142098991401680206444451741717260835993913103393541503,
  797394429940257089942235581274893941630135141854251543595479685897638060706736752811221470941813762165894967277551023725620359641554494013011804510714321550021784107959021813677569464828024060210657436365792058661129561384953449089711187850829424537886019882875390850495159225870729857123710813578425532427474812907799594459378462845807729149125309160171792128345460391064396109046213472733800106534966104231929753,
  873578273972268990165474301099878202049393823883692717339310403025809099214044825052487193480879547408041606054763956167904521482172854188099986589002033187682083429920030206098886335032318227618771813196368246587980921493362545757311185739374489960199261599572672251637386263984356946154438894514708467747149132006627378513914282783063137769063560431720181780788795781232910468437757294142696232622633789345353537,
  1047183655276961875732414105785312362587751014384598229612706849630974211106202838106629696186470865915278649468919946464467087489569318383128784285893276163191615977826841614102127732511740880097698753998607441604643607645497349496637760485740248291365683769833023498629137120576056875914236951849601274372582274376363729995537832488204779833516663357362144910252103995124314540884604051543059886965720773529700318,
  939126103622394805626396785524331431303864507611978070316774852726067710063486799461176348105416221113761906154064246465984332054939080341506548536266225380774348740835312915726178855312546965009445091228915952942004083243469512963291318584790649172735132184267395620970597413013138638481029978836098734045750545627652118037691138644180278599285391699786448742327195177704654958057088818543241441844432137675341349,
  1035843198544925293090388235389782440411870539052163367402361742987049157490584701765001998631239050227090012273450504833394993302225417873634555435095546311350331242521230783194126316915547994405050081382606031569174935664404638467612161650366333635181057442080162104960894502124675397586656025311493110635030321822126482779679945318135880188990153438601657162364513630124781923460101383760143697808025123742330372,
  766671420923101306818613964963333070624617339341008377519844503556001396924569766272067468616144185227583479952239258101859703061585867989034895758070865239975927321595985619895109344623666772745275736585576278869659161327766093695057247653669346075931320103518451182047428749141388604304329122314617112828817827972968187663321828840460156033663883860667201152763661269759007716318147279967827529827768471815105491,
  549529594318690446877872484657851363926242359794135683625083282985964332883527874275479588300231969820797051855126763404810393625926087607249087516233289041919025002885095867719423051433108797979436389096405410829015529993820800598394393608674864734243025485645316308462582809520804578446840289371099155863159238416804603631466607249155764353130178490389199974880437094403137849001932810199261845538507935342822665,
  1162153066967241839001386339271547666543396398299226112803338047333924074805615688909582741556531326175091796664429161037085678589778204405128387344990532523766101006649940293833742993783361045617836015882771132925223261989937048375383287373767310124620065530547292787606411434254535669865621394183672546478632971068035575637755908850149498475252413597862903403654717127864839479943757927382461353209718853261917959,
  829155973620744174160130641507254515842426794610741922651037299243722803139103562981242356272178568391421697713608500621637554685962862576367378380211630419366872681379221428022735620280923832702121222407612691426015263884874078889765565824219654197825486584029682175754882167172698437788091877865525250290916354098712180897122520642672591846625502647548408291377806205586705649644825752506575458373515175273876843,
  871892739969959441729996870387156732074823001116486462610103750010207385371229034539482899831505782523708959662640638397292974039035148303438508064093910846512980659879274556826030488032945088473617086090629483856326765238521212712435443194997637432944581716938483322527708654270932853447313741187211224295288337316752498469529810872285099940366230061957769086988790436615769336463418183243328156819510952180861178,
  671743657172116781655536958246676896754746055019872203241478208031976573174397464342350623437788743725582121431253430970631582506653723348615107772702891209363698206427032896154683700353042172293971086703950588609315725268273208020360616442378640595217416120699256331396770214349724577124017803131057386797839309879080245153846489606817540511778173454819650174355622972297249079892796167063469633518578429185774683,
  809420985974725415198186792827037025897889052095833507287467808216008776749427996018147222494313224463331161118466042507809114279481919684983340792978762729874144103661639082399530300026028546089846413778278052009891188982012094392866114268552348289867837063914518406636491489618893678501512433653419375257937374757998299374739479380071476034890575935577806097896859330707093737604933913436338754788253694625890545,
  778622421641859502626380260035804736844743013459774878808833355188598014454217143883344531699538967308950504706438579739557001254776077950500757785042904197587071905435340031041943105630032833852000087380130755948393467645693980235920729415929244254699939917735837778408578141467710141168183795430385473167287805165436712866393391973413301033325600954473147230854159123508466244563892153664400946054307792294751406,
  515513052169623964091081257141742605288493191519478323245395957503165194200888518891863993252114212571565118025972829736365523728360293043773632289922100626727578376735433189611185408252018479804304836330893841572658968925771226019851009888938248406199323224003133860735158981251474005606785866050891630554799151163349019857530881411059258001071145392990871756542569971576937048458036442895550270660140388845720323,
  1075548696754459776230649096889798169502793535832994372329221683893911656630276629783708232560842680135027828990909308504886131438494679779723830453660060133845160146157012347118422998598233739864964559072211609353997265984800121390912842959916520984440381847660226875192434421029247183316066194221497030504890243616108783993021391629954087129726254080917491063898091140670958235667303559711221173299270606075383951,
  1104403338918634864040724115561056026487112963758355398129059840796741154624372603946115576144740153191866096117289143050321217933678710275092289215165756908979125411709574559281073978348660308247288726501800515758703693459270777003489055840487219097077906853952372142990390650417558340368435305124532552050330736440003411221700695430449221187754257276152378891404847055368262908532156099649196579859477801226482740,
  1036991038352008066078272912702961667796300862845910183404831675682401289787870444704589193977965163850737294193849990939443145144893638571410518001985421400351398180165397272028138430915868123432918888249047552162135319535122851122183606211087898099049519577243873825704356401752422128674243728963037427686644295322038060055130399075863507386998322959512467566126550200085364440519220856436495159231445649379684219,
  1007412360367760165128018416913010127088521496432772066510554994665283977856548581726086441070615656130824020864053285753459783948759265290110932765251752386056960073488999304594847599969049469596694578063080465667592049037299431274887145268056957764202874393711287912277532875254003003552094923458991910692571323310677443271225886678899012092112860335699396134437677179322850784735717613853266911319316930321750835,
  1172153644249458629454896145944014354366663928777018091192181163574878173511403287440422347964733526162116883593647423962849908699640091504796322416470558365770966275810634215105534813268290618015318041022204413515455844776449954297142863828512546762241590670141058174305362474209199809692974878076412151003140572466086407496739663997166467571781428966738623709651441427705350501599508848260131392545028628403019189,
  846189262458502251112106175261027508495637697684477523643981248748574982267350983447934448547569250661190222728040002016111754982848540946915931909962198993745199242506019472566763303436871842679322932784643127884006704776223306252744869520130573984107972553501506153788441270027458902036596574719026569980606008960945524667166576524219973544509164802824166084032845339067779942139055440844040226533964309014512801,
  644438428644046746794266368547585337432192741452736352554373971380487303712665232149388186239411028155315624084961607863824845753153513189455929839538352340113289001671876974014689579476868401884571352988895671647485267596338552664972228798807580948017742004667967859208734361295490478154462423936527258000462885115044111394281922885386664297087059625116869718610736612646434542578967554548307591954390476766234493,
  893934137779762868341235157215554718555623464740089741718340393649183303916428937006086191170135922254391493154260508069298872923711612122203596135170645729546301810519811295619828843422208524478173875451055207870926532014754482836270223768021440088200382883938808588414848944029139109332611343546072821791000403626866606562114718984016750569659002722552672830137935099832242837355310135161745434580418263615963591,
  828700536467087098869591903769543683024121581915026416903323255479805306820948687170576805450644593065057378676267207571647267885530467314619092635097207815055825050575029817292380922699792506736041578909686018080090708835395928301258870639001538492249855289499118279273219265327011819555236142232740404685091811671973165329086957846217712730044229190007649954801435042596280417786126739549920409736128592844169964,
  1030302346622522452270084298747797074932949322278014939180587187368670440614718302719484745678591318141321500633335980877759881870557951718351610288610900586006307360580182122783456146696209447018294839715208609610357343053240070757866897889144178504502546053475188616540469873165145315447080120289342124528056726577039738016596641023177578054083447222345466966147807626092176234835010774768185845197586067503913229,
  668365770027923853542626371920760560919813881254797696200973700748531615323526586392581047026833214570500004369004804143860828999555840833006656543590077360089162904872251218300954393384749101390703025615129568846214943126260551787461647866289338212042554461896019887885231945564433972457050070142090919350873708968912644397618351634382442230185580381728624223518711677218430896924449319876898429621519114243928722,
  1110384675071414400387821738813441050540708442135867436995744473961287771270058294410207103666639716841767593211914140776579003221763163309574053449902188695268393591881766327738801320578545584356567872558149981616952703285124351590409679846715821855670002150596398967971994287980326906198491783236736939902284316765796708465584067251182107021524925941787967219937264970533343261055247114142493386705092805113514230,
  704616305861244423891540193167508084398147351141417498081932619184881177076690816662288672148029684744147550288827469550230691032541592339564210144756801346852852061739774257929856902959605376491003083441330868180100356705695067004248155893407972528908542827063624703580361780574007993926818899895365098994241310926633265927671670631598140881830533646483178644572739188893449815514891399794199279055772920139636020,
  681545668692254234841088861402939617595362440087097841940717661587375199144317501555063601440320650258996934728122742703855512058973163846693539874453619315876723336277229372316799233737192451734762247101676408206605984264099644460807958415159484660966638444230089506415805441163066120385275669488953380494616315737027131242200966543185186734467207157141580552454779491823879230502112399465992776787532633810194966,
  846717963570971244968512177930197021181441687938376641193040050418848772237330954711099532066905046831924735199835405873906795825240861391648895635645505650296751526616669011963193027309801103570468521026196305787516669470448914087031964673145915532047350727314278451606714802493248524702134681970595333205897041590476907946305041267877558601920589772396853673411909445640257024279671227652747606849772182813745735,
  1039458874555370396751385579202555158845071794244252051267850450957582533724487886383691446642088359325210897801613687552068305329390516965257652486443473150351135078100330889958547739941725783237634612746465554339815304652802963800943447659378622218660673612566319291445598451163339255606358925538141114613918355846367616922590210665861228076016786849506980988629530369309759209898678720321789908414879055037325833,
  750995591154811987811848041766073251748832464533136521337956651758901229289045018572731936358549311167443314595258988346208093068336625366699664162106174755889691824344331053491517622030739612837610641088247951853449236001118742718932452877379809958980685618510435000136614822206771404245426560190382561024025262747934871111978969821524822483231775312398253476840513221309181656439528367610066680382424216069154742,
  1098783986171216549027849171844497545893368846912579694698727979184369663217581994266532064813664655923427948269269788970297409961110462979351047499523921166390808161469716129472224783833294980055366277459845169979793766166304034060454807888636641885054433106834247231280669560318109275455100139268107451816050342417821051262406346335153045097902626786494815236384417126036759570202779102316401743560593306811107555,
  891504926523300667951117859755289826617053454226842274822386575581688174571403600135395722847005384523932832105928671069678715929543149306467829315161459618548817141836789145812228164777797061829309029041061853073818594741344699043727422542316703121475746773583476463675698451525109426813102411616717475476538759378132840821104642250572909278530837835488090903175859529731030095437478478011266106022179202065478057,
  1104059220354230170458853903786836510882359158240308088716541401059128145778365644839605980795320641896733517504024825399797801115180412584184410107269351751025767774798768929678412365223721948352702679107937718958922999726701406102626228277670978988508479156829196033629824587825391557677977796091264094026596132545546969498540587696310602178283469119850187964243909598866412181341380447623556291855744340966207031,
  1029419585994784058122020066818263689012793181772574513817166605500033513278963989699334116017876475464014829073901359433269623829459032130021016443739035920098396983685026182285252555866142570755487244169417629030234841667395888537189022377123181636563089579286121304496792988160205241615767137770840529798361142677003034883909944117165902925177013090105502211105857660684204185224509917262771229672401977151658871,
  991650707015562061528112131391430674191448412817854736083505560641684551452560547981635636858617565633416080515288616999556668792607543012926906594052606874631226872962375856365107451471062795747543304443103324908466125392718028670885322247280202115320206208326129819402020476431306700783242257080414193609212844115511118255905883167191657471123287302456009323998132850489522855756598287364471462645197133524734148,
  801068993654855039836495153774959165178945256808307946644331918134484001636115328632600655969365706769788536979576026422154826564727507939329804954759611305035447891922550828114484405034920814759170227243725896397426862539391396562444727727790702591469810637779704322243828613321810373321834836628759277107768671465085508110957620929586366760172206390418787723337194375915950581287045309709565020692130990672116645,
  1120046152801780609262491810440882953580642516863287306808781976812037530782471070287174827584688394728700260655617700252026663066872515212619870202877478194163128003903975479907529169458567050225524088953544048515265079878692892140663298672963720802446064962096404208039914903200297981219096587221249316067334927880107564340748853883347259894687557227544640032276309954720714358480792138830352311736116818028754332,
  785676082103975359475505834685587284223495781991751625624783662282176189817542554895583109526022797852769835431757547281495628221547997483301547972538834110950086985113513366904906184104842809193624657617022467978253475568681464707850744058883176005989263596426992501965648605781265583602704649231727561031419765011255640327251034824848071867032217372716299548732555374517675595755745901420433902960910907620965478,
  589399805767793829355964846754513714369916897348326691626741141275562870611108845697192518621374849432129376010238868800012686383885415032162134040332885900214952139106180385423522999796440799338499685076489770234193587287881530570511003960902547081442892439671984098984562733407984247948337338373681568421359760404480939974548129756056665104050176020458197386273590950762179398334526996965080241407069214426591702,
  466481814755103039424121443493082234147267025910505028201600745360587594502579759643853428843480467876099807075467082720025392163840925146297745249629385959739595416898173483756806583211993513973869683374577317488788621746131913620949800052840806984919746110706818683727032286601807393355053666341898132438792726310245081554055275937492365762491113849309531787607476334988519765067167108666816119353241839018037391,
  743133840817372954876048709069846239341672263768965686320276573423476306043560352993762397470024280718158073438071010769182546319007813807855187897989270679988241757356084737504013460564542834984122711325129345575230380904882912040286543729917843159764379237592931322021441593381492243694899078134379686651460083274671764641091161033032650803628117408187944339894106223732716405111158651843044059296411070586625868,
  393032576177077243985107706096640351179310029384215109121449191807418058299646942758159262182262866539977198691239144668922876384814763505083319944847747824923573057581433162666136417985778407061680679668811025169327592988741986867667069946456389120827852459968517925686142295702681409492245990392650784272673256383965678589975042460997822988246093055456611548972290007787890706703336825966847793880367439576347650,
  1002261358227304066785318356423621569040077837089738789570508037019183416823111702253794442956607445401711835319110619672299905413195829135480247296896672312558592128031099743281970794431049916396603978794040152683669923394099710050918243104989262130822465428191093302758734323411394081389681918425837813165274726025415015023883402610394709736962390946124461150325270133439047605708178149300669874571173201582349346,
  523434649210424236532663865381696989182648396989534032372168509295632426707227168359128720151682942502180380778903488224860943705360809966250665086479913263418335249544296488626893509683977954845526102113128971161646541140882251880157804934784557888577962213715767267187350998844676962494920988924747732316822851247047770272577299864098488733970144820918479475643109142677291507945985897667022835095500619235355367,
  466099015580535445930692978837305299520328177122002017709786835613931293121130636372438222503044669964357210106354595347436056065821824621954794319960811459705939805641328103241836235901557632775360975791746592743129423685631215935494979344066723340834122117448238697835646546150316396160733232741314598504390888681559150121697973373859213107062518705350940914517548216790971739134215240019892683211558423241466678,
  593522975016040336213996312372208303761169487235270590872392253405838952498737477055779772990206679179229782608578956388968409574576774861509096468416073571830102312318569237402461098612861548184215369805395328300928720765476295499371935520970092584910290586817379507880042092814380362278279454097197121035385593210589504339453353829862685406884097296287778578451874256337221335021603319498367568457211998064798087,
  855603032915063783870994190281343389140215631463420930732601576496083607985614051368300671161095606681306261295248768824474108049181803868238489950318857232117158367400320524173289983628464667684582019235850]

private def model_packet4 : ClippedChartReplay 64 776 29 4 where
  core := ⟨⟨(30260368813/26247700000:ℚ),(307156657413/131238500000:ℚ),(877/1250:ℚ),(1219835070157/5000000000000:ℚ),(423610192123/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP101803D32000N64 (by decide) (101803/69803:ℚ) supportWords_packet4[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(153769/10000000:ℚ),(153769/10000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1217582244713/1250000000000:ℚ),(2977843/25000000:ℚ),(1524987/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000963/1250000000000:ℚ),(6724531/100000000:ℚ),(153769/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9740657969501/10000000000000:ℚ),(3335733/50000000:ℚ),(2977843/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1250000000963/1250000000000:ℚ),(6724531/100000000:ℚ),(6724531/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1646556593841/2000000000000:ℚ),(5258609/12500000:ℚ),(3139863/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1250000000963/1250000000000:ℚ),(153769/10000000:ℚ),(6724531/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740657969501/10000000000000:ℚ),(2977843/25000000:ℚ),(3335733/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1646556593841/2000000000000:ℚ),(3139863/50000000:ℚ),(5258609/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029097869713/1250000000000:ℚ),(23163301/100000000:ℚ),(5258609/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3583806238439/5000000000000:ℚ),(7401283/25000000:ℚ),(10011719/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(145429173033/250000000000:ℚ),(50488619/100000000:ℚ),(35730557/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1329105053841/2000000000000:ℚ),(10011719/25000000:ℚ),(10011719/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000020157/5000000000000:ℚ),(6724531/100000000:ℚ),(24396701/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000020157/5000000000000:ℚ),(24396701/100000000:ℚ),(24396701/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1095892752431/1250000000000:ℚ),(31381691/100000000:ℚ),(3139863/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(111938514757/156250000000:ℚ),(13189013/25000000:ℚ),(5391447/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6307404653143/10000000000000:ℚ),(50488619/100000000:ℚ),(12962901/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2604094635833/5000000000000:ℚ),(45535313/100000000:ℚ),(45535313/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232782969501/10000000000000:ℚ),(5258609/12500000:ℚ),(35789/2500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(250068855377/312500000000:ℚ),(20916149/50000000:ℚ),(2781973/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767142019501/10000000000000:ℚ),(31381691/100000000:ℚ),(35789/2500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7164064953271/10000000000000:ℚ),(13189013/25000000:ℚ),(244381/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8535216478271/10000000000000:ℚ),(7793009/25000000:ℚ),(2781973/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975349778271/10000000000000:ℚ),(656157/1250000:ℚ),(2390247/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3583806238439/5000000000000:ℚ),(10011719/25000000:ℚ),(7401283/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3844849838439/5000000000000:ℚ),(7401283/25000000:ℚ),(7401283/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(145429173033/250000000000:ℚ),(35730557/100000000:ℚ),(50488619/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6307404653143/10000000000000:ℚ),(12962901/50000000:ℚ),(50488619/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]











































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP51001D16000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114041255628, 10114041255631), (10228487352632, 10228487352635), (10343336597414, 10343336597417),
  (10458587316359, 10458587316362), (10574237855451, 10574237855454), (10690286579891, 10690286579894), (10806731873738, 10806731873741),
  (10923572139551, 10923572139554), (11040805798043, 11040805798046), (11158431287740, 11158431287743), (11276447064658, 11276447064661),
  (11394851601979, 11394851601982), (11513643389737, 11513643389740), (11632820934520, 11632820934523), (11752382759165, 11752382759168),
  (11872327402475, 11872327402478), (11992653418933, 11992653418936), (12113359378427, 12113359378430), (12234443865983, 12234443865986),
  (12355905481502, 12355905481505), (12477742839503, 12477742839506), (12599954568874, 12599954568877), (12722539312627, 12722539312630),
  (12845495727663, 12845495727666), (12968822484533, 12968822484536), (13092518267218, 13092518267221), (13216581772903, 13216581772906),
  (13341011711760, 13341011711763), (13465806806736, 13465806806739), (13590965793348, 13590965793351), (13716487419479, 13716487419482),
  (13842370445177, 13842370445180), (13968613642467, 13968613642470), (14095215795158, 14095215795161), (14222175698658, 14222175698661),
  (14349492159792, 14349492159795), (14477163996630, 14477163996633), (14605190038305, 14605190038308), (14733569124850, 14733569124853),
  (14862300107029, 14862300107032), (14991381846175, 14991381846178), (15120813214031, 15120813214034), (15250593092593, 15250593092596),
  (15380720373958, 15380720373961), (15511193960175, 15511193960178), (15642012763098, 15642012763101), (15773175704243, 15773175704246),
  (15904681714645, 15904681714648), (16036529734724, 16036529734727), (16168718714148, 16168718714151), (16301247611700, 16301247611703),
  (16434115395151, 16434115395154), (16567321041129, 16567321041132), (16700863534998, 16700863535001), (16834741870735, 16834741870738),
  (16968955050806, 16968955050809), (17103502086057, 17103502086060), (17238381995590, 17238381995593), (17373593806655, 17373593806658),
  (17509136554538, 17509136554541), (17645009282451, 17645009282454), (17781211041427, 17781211041430), (17917740890214, 17917740890217),
  (18054597895173, 18054597895176), (18191781130175, 18191781130178), (18329289676506, 18329289676509), (18467122622765, 18467122622768),
  (18605279064772, 18605279064775), (18743758105472, 18743758105475), (18882558854845, 18882558854848), (19021680429813, 19021680429816),
  (19161121954154, 19161121954157), (19300882558412, 19300882558415), (19440961379813, 19440961379816), (19581357562181, 19581357562184),
  (19722070255854, 19722070255857), (19863098617604, 19863098617607), (20004441810555, 20004441810558), (20146099004108, 20146099004111),
  (20288069373861, 20288069373864), (20430352101533, 20430352101536), (20572946374891, 20572946374894), (20715851387677, 20715851387680),
  (20859066339533, 20859066339536), (21002590435933, 21002590435936), (21146422888114, 21146422888117), (21290562913003, 21290562913006),
  (21435009733155, 21435009733158), (21579762576683, 21579762576686), (21724820677194, 21724820677197), (21870183273724, 21870183273727),
  (22015849610678, 22015849610681), (22161818937763, 22161818937766), (22308090509931, 22308090509934), (22454663587318, 22454663587321),
  (22601537435182, 22601537435185), (22748711323850, 22748711323853), (22896184528654, 22896184528657), (23043956329881, 23043956329884),
  (23192026012714, 23192026012717), (23340392867177, 23340392867180), (23489056188085, 23489056188088), (23638015274986, 23638015274989),
  (23787269432110, 23787269432113), (23936817968321, 23936817968324), (24086660197064, 24086660197067), (24236795436314, 24236795436317),
  (24387223008528, 24387223008531), (24537942240598, 24537942240601), (24688952463802, 24688952463805), (24840253013757, 24840253013760),
  (24991843230372, 24991843230375), (25143722457806, 25143722457809), (25295890044419, 25295890044422), (25448345342730, 25448345342733),
  (25601087709371, 25601087709374), (25754116505050, 25754116505053), (25907431094502, 25907431094505), (26061030846449, 26061030846452),
  (26214915133563, 26214915133566), (26369083332420, 26369083332423), (26523534823464, 26523534823467), (26678268990965, 26678268990968),
  (26833285222982, 26833285222985), (26988582911323, 26988582911326), (27144161451509, 27144161451512), (27300020242737, 27300020242740),
  (27456158687841, 27456158687844)
]

private def supportGrid310SharedP51001D16000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP51001D16000N128[i.val]!⟩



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

private def supportWords_packet5 : Array ℕ := #[434139126633207479715869406568876619318557341245662918356772459984553193279825407616443714718758969278871650779119328951005505935927128044954250971261834719282221161557830192274198429952947552724631853557967752911317911224362597493928337730445945832640367225947372637401707125560142413782418420210894507384612984737861105653298918981403579714239651035641940068557299348178979695426204960121995009415580021078080652,
  807596933911236432212021514970929651860367938234516386708837237178187308332982397563066317231580419586510980161295427096445263253347130646746006920453727288448463285980416277555644852252279401383596514583672805550542437492089181184443344781293832585470372009064280680776100721580337547724598613697155268205929387791339330974512850049792676279128861928020540462536730986593036733062380684052611417136761543977839223,
  969233923604762504947719951801322141269349161216176316160261547720438254047938776775127711574207530742420899427075699053546290025346133683661576393597934309609938840658469012631470370186368209773081898897876595704597524832607166052674351806800204146879974016446850012914982693041260144443425098772640083201281735522176834286810795263610449199565502518102356663490256755275516738673237449692554103703572552051567457,
  934637706857848124127815056051008787551427645912664223301231484305761481957227994028210224491167120894805268562916547577024220030386412316351514431874664963768772034834883104089293766163060041025500575387979070765351931496899285218333192539257031620243430847089647888633961201025657647817642305384752310046702714345086306795824522427889439048748532309981851362521903737868456192279394884087441371263927710506852729,
  1039668542077002364783799012550570546150487105378501546081911453191827530975693420014499209776381322781258125334893306553481327320680570063276830269893160528696809379848044737132393550170335145270787367885916308015036726111997865653805087803216879428873101105971723849124422429554668272976033534147020430230967443039393003213344412011807540198216060889294780843389833789925844542170758159254883302443093380350798169,
  757779939971259989809737650388047634080998935038725431538671566441868779498240895903607816904495070867907261859577439746790406217590143978025188040360645627758663415292621749529115716733225724487535462917136715378196215904581284427824101492458548140765889387438194929010413376032686209581056886119024668325834737381047869336165338809787595327828589127831883260194287740195472828225548217821701060571314310137678349,
  774910391931060736943314662785160359025830702860804422996914140234995413553721873645310509523288440164095854985167305677060725153585344317349782509550255026702556440791368705980488271639148693599640126523144669989634061835772334447088965166182487593361812825661816302115996820662418751738224574187704978414527787251598018717870684511503758373047778150975765029820513909181570488410623696131738874675085519062731560,
  530036639923983334459513555128706145890510750223767255020761865399743153823411504397634692188571433466475509310825905966687998243172600630018459771225460452273398756764668089505457249799245789968984328721935261044053687688647467137415883843733717241720479918392197225320304831011081131668362463356523598997587427623118009206820903183668537056033804420896256067965183833012153177784909209764837785631493382006480409,
  1160742902312476793892458069154910516210856956491498247643174596075273453669316654850148965090593194942006245856207001491350354631792159268377763803918532356375707752431092554415207753545035916290277918486185363342711697770977132409729078091774588463916297665799934446565908036843168944271405397624867454494431559068042125289778349997305108133891275769088790416647566059290716178641269021044271629108501170951986598,
  906046828878253549460108591187876947679617735458011653922756450885231152072087590249413269740107707074516230479837472400050246003540304411479555641441331437844361289214190564766551604880062968596291085472976780101113004289193031190038771671190515314688089437303341610323607015884487816487125260805778639672397189585760283751576052774202066348422146409290751678614665268635914087739575171676071048667134428426457337,
  832184349035360377617385933668906948858895402520984102814580463632356956157988739074824438430260486807017606626569137997056816306659364979736531536699316722391785792120716881006709690332277960943361009440831646509877709936361305607916567201260461776350328951313546291549672765141949192451149602142401259138192747022764850018732811848829185504607263032061582288228493767504093280893733813024492355029902384956785897,
  874399602544503978704774953875142307516700414545496687576679070994867579204928210870221896506759735959756875331953713666791455287486093058236351488211265376112451072583945629469911988842575439987258180484600841157711343549043309003692508456115471941838979171514192511740750695841292890697379568496487155593404438368216182722050237542244500056804605564329009788017934498693210599320176612134384895926273312393585756,
  399825084988192251050349707824209009492523801065327329949002071998504215558180720647662935168159593504761574902202636486964298186567776193712721427810492148434734083405956288872809936409309979546051879255675155162780090333476621676273287475032152298382948331102918832466111915479203332458919436003045558964192543237971662598239516504855680187105988929148505594379184521252901138632878847469267099744338301630352276,
  378792921878853130577198857970206521403972531778754849475298845009396874676847346954011391642506403406948703785823911583542144937048637020431308736030315111434112718601135034033905439095107341096266739279433538868422082150639297247774474343080838649354510440432553210424950855332017795503306251525718240683132483326150357633275965732762482889655647895891346470019005365405198385495064870094594973122265987480459521,
  516212365512525937826496765479538369182119427848609684825099936499875712974457720030729344465454565127532489518247190009109885663511227099919461218551741138113180484571460775091108464433881518765340688502983934667455223775265605732879547511201838672896645185876294399608178850194752414883827494586880810720281975838869222009256866139306508933689353598200194197427324462298012207102054347892891414205830916981931925,
  666859744459418739537352855931089265022410432658877099021610885240480756025445616705038960953818142426561131313187303907376179867102679426677098544110019012454478138040530360578489654566969706435433372149593864598205769259552040718847136192707457279492971105698376677857028224051985632557718538329333251590230584657729366883319297397892028542358774304336670525097393283661530074166665311809811801291949497811129601,
  1103845448736080953792023469755015038793687853004627352391296482132517563166360657466102786834357159527387852578417827394667224967315746159015185966849846108129178232056715662653652075476369997384641674825703922209170898631196014883017176851608065457231379821859314877791899172425200145473254197786586238570355813071364728631695277850442815280059652071227580248411378618708274398039089005340884002182651438500955455,
  1002108895775015735964877597643004769595131582079470069605343233569355241544692136756290927348431454914032000249012400938104560636100325049439062968127436744525125767228646813983327873546648747436825413545428386993671229287643751797454306491647004164515072046591027106137001853194093734901916858916644311597402874144445630236532015600820934609955590173699561873079051065684957778053424377453896158024032122419011864,
  612853402088831193529494178621427025751559874037871219533946835808571503773190156274410764107385311122984100184401971612146457271650383115357451355004751475279121676497772925111455437109625028457950588754946643077536251529923405676448222460685891694016400085786863229009981253454819147585253516762650890605271117596314752378672673483132363585824484993160758503996835020395293735589355741154065002007491015386018963,
  862436775712825618036365024364619910898743868267153828566926353998595072401959121283563102640399633800148807469143899494840061438790405571802490801113214898754898397673312139201871641885749276209423818400990583099843889578036540201928899998109860169263724537023514915793844924262014726815382432699503913900753882811732622128726320022777260153322990210031467554444901851092791595590375830048552586824998098642950443,
  648423780520411139248933294232725801750688861641961404622027649381861473292575185126643886543061079350922648911945714112481139331513532037111485909740331762476701427833821500043682710034807745119096875415492837459208174584623803299758495381801925375829864858855108842954352904971295949225020267629847399919511374364751974428984311616602342365506931069980020799690429694660253287722321847650689998322206334497451421,
  634810974493120990323409886599693833254058649641623250900549749593777836083095311972709277309996109729413735207960219950332570460706174044201917504388080013709804105027860405922828401331479309615044822909911884841926984779566713211173305581034240063444381045732348973653383333020883571608682887305407616588047637132884382697763454335235425372730943679521412581652733287934667270569053907940345462008889433000755327,
  824192448990741355227568453285555862787245958227779125584632280095220732927320969475614741854838324812770896077664682901373232065375048143024745843405425215926132331896553715115649573825788166485877376656623217434103765728977366848319209629246531363631021224937237444057010852735394149195627034320527797801615206111616897050030652435631920130342443379732688677511994930038380950020566921192217986179577334103360522,
  989885253703427418038433310087743999092230824299848007407124509729191488692983938257248485301798521789038485473571570975213275409927937752011444180686835506715028826998476031219707669927755849916943195980811082275657029275134801443130016691440624871030352652414175610644133253844578035609116839324650940147323852262638980920518895603877174764897534594394986966189709874164199208532320361810687924600229148108872616,
  698026584011570285199295682133390846780885570092030734638263853177099854493659239490564347656533866916487755768063010822277385564837742285759707542788350159536114401922644647401338070377563951015523421423336117754319017818891315150389085071944857629841892485573037708792587253262832114191611649818313940618034448430323293739433870101837320354090399834715712312688665355331175414111396587176970299941132534201012479,
  1095980540683217196171443140822950150060143645852207193813432703226746375775002026846438933950464599363552234944806394711683511497646842773473922913608523678497534733238889719643023171703709363512333708926332020643860908324848506822461259839907724424770463406632079685344598044376656903087125790331781479955447860267688642318774805274178247804660248363426905692539862237730560062330517284611636181882271717416394563,
  1003037942555116322985682752367520462229440976940934061906610978527698950638615200900005775433154027539585686245740064873889306179287290851194516012656024376110995709770435382183980026140672351805383701626004443261782911537161004358420281010284410348354295871539725082941631240728922200648078623780423859534070027741776969406018711372721951270942936351130778719213391207925852389543484935157767425152405671771775793,
  696501506386419641127250336771351681963990414463268527788801649445355331152177554658211198390583312840543478513237809543113284302658422424399623557764273841482932978814398037449550376470600062999795494317960622283664634877930056266193327488168241826389914679303411773696917481516282617911555337191418578573179377199516707687747676779622310217086418158280422777759444920442973226661572179085350676867670791359793669,
  472786232645247638680611541453791743287384337734009930804146093252043391042483669975466391338515851514106627564787217845178913557799849266317738091721843849580956669849781961002895234586967064430198793368970958212408898630173335831737137104539765501093755756855612526189644112664542367848353038470167349508940338210058695222284907718914680994284237084261421373554037538318646954935899068165887761178587560817325060,
  1079653636073026466797435071504640599422725515864513848589522334165454190065251857530930589618751448718465157893710750939348792021739590680030011700695286863956987543475900027563443864007657397854121120703619995553946043016563951400073646349152311210025885376431246377869771057012186720068063951291460790424511923522059680196603291894902903618611236706644588464193657596272813599237581444256516577371300654803222748,
  688021915345933032798467593683091383873690364618432669960037636668532013947486126873974528285454826240751814679591869016026948962131307544054722399111664384269616844981693561803685431426301566010742229156941793591482903295821320011314568409949243364844414055281694487063956084076819903650281986816693619452047836310271701064288476522300184851622039098506194502928579533570511814853189027642700940163507823477463569,
  492814161165401004207142776061212300436512787207180087075677604541595527376798829452730027657334502502047486560086756461440459300511422104326426072742591044451317656845846047462666316386801720065729538466783901764549074208375639745532908752342668576432599417057443932654185031897670094388187525331378783343903766039752984323387995796043745473942213044787574475149781743727777733618309437170322213973245540325296652,
  415612616233003628114877178070597807968702427316381320090832367703580484833968505673168167191425494852974274312773677243513044690630608841835284966994106871028020773267967001390686870649521635342726750743811540948792075267361020490199036050993235721737298638048043889365723188649779585966615728164981899555820876361649037932464387888726846746786999162527706290213462467629843478630478233327306782894459936202007143,
  735555569688724689914238060843179923533585588455741493909370042847555491775509870367295350782817290723203475137344206134990661789082168971986917899503423325547364590105751587541902031894050167633191145125322875189757266746869144777212926037359516052210958050376044186225028843867457503983484459157251645987574216247170273203347125150211748985988904101233392759162739218725720567582430625862386498853754630169864661,
  576349516461221852708259223070702912888473590048493066849669852731773723216713876179346209712023418111403991281618233878242000524947630501090095626079909562443910934944716027520804079683161691449364107510299463303705587380508823936030772409662964371868216225573391133009407872636170588967297907690254222636988606887856731692789878506105592448405686522897047513969372678850615542509713854056676810984501699955349253,
  1025381471243458560090207064350725210864554512953146423937834971469897877219761187498444543603091808073753677828337569372506948394045960950180714616353499468843164374770746679191844553303967442782914001400777832953182619698057482714038274913341586977831965694795901655899737703254014425432812953827382900459196523044895055469970770434345507733175824835596966727931071393758902756954640013934716198037999422632392116,
  1052498677070641023246749795972595698086220432125705124844472242434601959240487918327441152385573939785716491015186620280703139280995513041904960438710946108739799698105390979043121415360281183977688279880163157364305970406924215100128050756557088489397184886731235603679970315087867180373760060798777847804017773053121042563920247738996235853594745631607601653843281157839011906537488258340145663282029847025953184,
  684639598683330456354797061040901623891923693983656422854812346095599232952416616932509586025623493060920322293827142829434069932252338146814273901846862664230683585321933067316349761968139709547463604178628118761725933701812561222287545715724060722789381034788128430410303938202922523889418399134566624149081030924911148223851934377965064401693339227287558413832976928917887860391615453271627542187059362436860921,
  580064702374019470764702546984987119913294788850401119462623637067799065328917939762100831307280719938041970875139855640796745025764952843137913137992468219881636662421186373011609712543422513997033632589757808155536502629689937872617845915593304453192009473540878662811149644472160811257717310940326088981489549925803421087339524209637403449618310213927744684167698332345232153918252452468351591338478062639159136,
  467494852971705186990578744410227132696550890615810606355185161674929986239926085548099101950353466233087968865016161804401705377073870634427664596744397850437352363842780254994412170309313731286755645924627536297789056498792969084466768470859900512213258744450989996348709961176922089306187118237500538212788390981706041057026722266296079237651464440602613009996285387569364993692715411559563544916372998390583597,
  1094437780776620291357134567855589536580265760692189223859310139848779368154315024164682271196079759555473224563725126695012505499665421355848792798109544368036008508375136976928679963888421378110219115482897290734688877281519889555429433467397621055085068114419025493809968513555671845453786847745881641278808554918670115165584358168402207054627553711835378004731843091935604414964303467018322757310332526060534584,
  624882483003391066797951494237971367825143616548626128483580328186909964686034999179004858612352256779644723204154447061371524639199421878648831096289206872301833645946525106041220642063919081372448089356601015644526176779342446410009928165458950492596900796974889194978885568821246484720295312584509933686498237541142983994546053789922693601324402915912192071012320338138106841190626541748021529305170926452119764,
  850004136510508560645696180183508259366973073818589006765462569784276141385799970230872745431133521290606741468016004998506985695130153322654161356604121836358221396146968381887467120164460540491695134279256038370031616059663679620753148604744884762058708735478084168038271730821865293008038669139723054815623701894218362342171980481034748099260991596958670874615726446290561228227721343404651161665598500591463629,
  853337211857498518639265253837931948827474562893663772516659871823097628516188693776308240271558162448300488640970149783517257539992509870352781498785830319824151527839220685985848481030149716571798946377874835961764510152670661465900327329986894445310469664303144257891932862890164654907139702966863034416144942838040977709818511315174608039733875014268056672682675664882570986456212877594302609466583049410399459,
  475754479080901960953286024267519498462234529325291785589153169607372270415673426154052908835448500046388721708892279542226353712783783312984210870143031338655809368563803714275906521533036184239262521571220243954120243464704531317030986156081488841646427343081404822210885668474003883647309081333165874187999580714547740157671141335102389130082681640062386502252162807374381976016030573627629267026433759207380234,
  352806604018447084875607554179111273180056567410393321919828631864821731243608170738504991664394502257161436147441803488969263671763898937523462230373241817602545422599434939855212315919123396601078668650525256698881466941330302999503059489361477345185606242933880229281933448036135974256501268936529608829505355820404402768117344599127541333981292496714332073774054635858452324727686982986456188198238168295489124,
  5088937378134824585308596816286629033200785157333217839241463708793504751142524574816451916303739756672258151334235264230984372894565385995340979633408479901797697152927986421510513246574570694130070633724038258669826004186974713438752715212651746582510958716]

private def model_packet5 : ClippedChartReplay 128 746 30 4 where
  core := ⟨⟨(364476797717/315589300000:ℚ),(3684355875117/1577946500000:ℚ),(877/1250:ℚ),(2434362843979/10000000000000:ℚ),(84509579457/500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP51001D16000N128 (by decide) (51001/35001:ℚ) supportWords_packet5[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000917/2500000000000:ℚ),(1521559/100000000:ℚ),(1521559/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2435478150917/2500000000000:ℚ),(2369011/20000000:ℚ),(301817/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000917/2500000000000:ℚ),(6683307/100000000:ℚ),(1521559/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2435478150917/2500000000000:ℚ),(3315479/50000000:ℚ),(2369011/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6683307/100000000:ℚ),(6683307/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8233967847429/10000000000000:ℚ),(840079/2000000:ℚ),(6242509/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000000917/2500000000000:ℚ),(1521559/100000000:ℚ),(6683307/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2435478150917/2500000000000:ℚ),(2369011/20000000:ℚ),(3315479/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8233967847429/10000000000000:ℚ),(6242509/100000000:ℚ),(840079/2000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8233967847429/10000000000000:ℚ),(722399/3125000:ℚ),(840079/2000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3585043267057/5000000000000:ℚ),(14766529/50000000:ℚ),(39991027/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2908515554557/5000000000000:ℚ),(10089799/20000000:ℚ),(3567823/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(664718807447/1000000000000:ℚ),(39991027/100000000:ℚ),(39991027/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000043979/10000000000000:ℚ),(6085907/25000000:ℚ),(6683307/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000043979/10000000000000:ℚ),(6683307/100000000:ℚ),(6085907/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000043979/10000000000000:ℚ),(6085907/25000000:ℚ),(6085907/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8769153947429/10000000000000:ℚ),(7825057/25000000:ℚ),(6242509/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7163595646211/10000000000000:ℚ),(6588459/12500000:ℚ),(1339731/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3153977954557/5000000000000:ℚ),(10089799/20000000:ℚ),(12929867/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(260330092239/500000000000:ℚ),(1819869/4000000:ℚ),(1819869/4000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4116983926371/5000000000000:ℚ),(840079/2000000:ℚ),(1416861/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4002204266207/5000000000000:ℚ),(41769489/100000000:ℚ),(2767039/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4384576976371/5000000000000:ℚ),(7825057/25000000:ℚ),(1416861/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7163595646211/10000000000000:ℚ),(6588459/12500000:ℚ),(37789/3125000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4269126144091/5000000000000:ℚ),(15546307/50000000:ℚ),(2767039/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3487854969091/5000000000000:ℚ),(13111591/25000000:ℚ),(47543/500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3585043267057/5000000000000:ℚ),(39991027/100000000:ℚ),(14766529/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2908515554557/5000000000000:ℚ),(3567823/10000000:ℚ),(10089799/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3846492492057/5000000000000:ℚ),(14766529/50000000:ℚ),(14766529/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(3153977954557/5000000000000:ℚ),(12929867/50000000:ℚ),(10089799/20000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(121517887063/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(121517887063/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(160172119503/400000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(160172119503/400000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]






































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP102201D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228281855700, 10228281855703), (10458170288967, 10458170288970), (10689652006790, 10689652006793),
  (10922714023605, 10922714023608), (11157343649756, 11157343649759), (11393528480543, 11393528480546), (11631256385833, 11631256385836),
  (11870515500186, 11870515500189), (12111294213470, 12111294213473), (12353581161937, 12353581161940), (12597365219722, 12597365219725),
  (12842635490750, 12842635490753), (13089381301016, 13089381301019), (13337592191232, 13337592191235), (13587257909792, 13587257909795),
  (13838368406073, 13838368406076), (14090913824018, 14090913824021), (14344884496009, 14344884496012), (14600270937005, 14600270937008),
  (14857063838927, 14857063838930), (15115254065285, 15115254065288), (15374832646025, 15374832646028), (15635790772596, 15635790772599),
  (15898119793210, 15898119793213), (16161811208301, 16161811208304), (16426856666160, 16426856666163), (16693247958743, 16693247958746),
  (16960977017649, 16960977017652), (17230035910242, 17230035910245), (17500416835932, 17500416835935), (17772112122593, 17772112122596),
  (18045114223107, 18045114223110), (18319415712051, 18319415712054), (18595009282495, 18595009282498), (18871887742915, 18871887742918),
  (19150044014223, 19150044014226), (19429471126901, 19429471126904), (19710162218231, 19710162218234), (19992110529629, 19992110529632),
  (20275309404063, 20275309404066), (20559752283565, 20559752283568), (20845432706826, 20845432706829), (21132344306870, 21132344306873),
  (21420480808805, 21420480808808), (21709836027651, 21709836027654), (22000403866236, 22000403866239), (22292178313160, 22292178313163),
  (22585153440828, 22585153440831), (22879323403537, 22879323403540), (23174682435633, 23174682435636), (23471224849719, 23471224849722),
  (23768945034920, 23768945034923), (24067837455203, 24067837455206), (24367896647743, 24367896647746), (24669117221344, 24669117221347),
  (24971493854905, 24971493854908), (25275021295930, 25275021295933), (25579694359082, 25579694359085), (25885507924779, 25885507924782),
  (26192456937836, 26192456937839), (26500536406136, 26500536406139), (26809741399347, 26809741399350), (27120067047669, 27120067047672),
  (27431508540624, 27431508540627)
]

private def supportGrid310SharedP102201D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP102201D32000N64[i.val]!⟩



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

private def supportWords_packet6 : Array ℕ := #[1027122580982025255600871365642677143455266960190247022498499229469559598420138341487707500952406836208009535897121611624443094988905543291566431290556623098063373206738447977500809727874756691664946078532019891874423586911420721819288765680990461664633852704187923499954587858058917185089581557912624757593515393274483622064949544515522919831026441434675984632256515359120356357248587326592823085098018445931639411,
  756420264887584199638670376041911921436061148812035541547207340494460239140812322154900448778407771724171904776917543783353418678458447364201760671160532760652960452762072421454736162392564012631051442973321768554471620414502362139423996279477728760003793628921249672453342186177977609729456500156398790415999581360181520242764631971617798166189709808999830958572260485400135978243728439537016866417883232155591211,
  990898082715895863108452598396147647703154420561304704737391597273743741378229076055751623339484764199959454446601083094337670531336750292928451749203727537481793513429329592786829634239019354065814778287825150115117909858092953874815266263679449146804666932874561422934471841299104332498937834933307757603154372676753102305817722397165051625918409994068581745079395434979735911598907310260530178643392763020054222,
  479871393207411321809575646888338195325020077748727756204848967671560879200004467597308190847079149669083459909385420651365641840315149721120166328742622445062090044268660318310119179217378211770232486120062891859298151223978524204529650858139312189168535764660938762380996213561236510234872660074785816540453047538940983022223485886292295505715253962902069082002483406026676402304884377485602927551306400418789307,
  473692105137384237245956780262829928645489856488394848701729383191210003821609790212846618558252683714601065164863864244646362244288407703183435971229683349241477687235896790135967236001645564422049367045403124909012869322209018549768735406884251993693150253974610093434981910954476868210557666894678288395715717892139722692623819907282436258558382305193948849740092481231962373190911477409724290518390822620798322,
  1032517342230834440283478391696571009949090280405524268062110770038495092804810443622694241052016108121102162507207505200698265618122238918063379716749754099754950915963466487238070109391061979431943647333135586858031470603350443681936755913724930049611784294542985834501479003713491070645231857549708056515021530129767629051099821869947187721581271785774224758512208289447182278538568031704347305611793406126112128,
  897727632599417482778896638206389692779708988664323611170650283017945477067779873290331870997441934895797757545927768918812962203625545604732049087977063198669442867911979779633350077938932213099547098329297327514919679427554148108537987974084804369122421739954744607715256739086244623594923737867020181703956649940295658554206192547568389796174798589405641691060019245582217836030614577576773387409752977498732839,
  1042123938699882944529721963096320966181516699884460318623660571623095705822257319790456632844335954088633728332613359068844038876375195505713113419802093047224755815823346966996024897525716049764398319514687642917693047797979603079928363666451950464702459539435977529532548819206326603609883898809985070883670130426776189734123581979000069471435864483748404012541555708362706940305546052717369919841252899124559768,
  1161238150698751607078614826960806966496713682869107745461774679010881017852738577708613454409126932668451558505144501274093336523373822540264220603883123906219536805054178045045464773472917374115662167467321643120991654584690885811103337120437329576498330199993465390550179211239497676755608645093107514313666083865002350473880730139619919587268223059482706414162193568769476542841084623548022552582474268613498699,
  341974764151220880626125778943782846622028806924241560621799026494783132960037574354548615516795022331628836183404425749456955534685445612613708606316914698497330401929196887567009827362230801917336710287614886831401122776962831651148988948231598136443657121764202373810524868083811644799448690422989861866465825545470909579343314246567296132328814088162348816129885478674893129747691882019020077402581963379194147,
  863377410412535084307977657005372197940044827306776172138331500750135455035095053665907558936811798339369955130106175077102238059045643688628823185910693754896870373890944810182735080409869205277386968151738838920176513627203494506328519030711107011248719038154904850700427548964729079673810928941067012309310110012075837605805972710133040894565511276701798282060158552439537045102800758753489937812359368763430554,
  671162549652429798700876709464523189303705556943061788429221104033662699286788432606496040167520514242582803287197222779381915418359393175318804071756819368691066408420823347458868049929930490599669294526578670908658496069920657990603313669457950093295022669598964078648108558001199161463054616567856935764781899510643707776094022401024711182813387518586555476296114562698340736446776315223903070554097390865491751,
  487233188664943076598062776318389134721004079704577915042564831705574280015558952669716321855936130598388383037871474426321088445493410991540142997061925421251395744364500844932743453208385305643034358222441306066820665243713835212772598054975336680370373035693013202301908021562421954121934883274035649292998981251309857293796034249907570360896505390248202762309548254137884761500836526410123713321356268787141682,
  784853913271306973902025965254062335928600326198228906663923432277413950926994584557259541334561248088034434918957926550995551186502892291716095021990898480842873554984632073864853465119107290196607284796459829450277268644176257203424896814698970264308702806551589019014082862850637100803077814166372793750982391511860335045078239785426269545905811893933736610547475537303406202542621168328711316376097111044164674,
  514706216905497884491836833515862081961922915432187464849716740847094362638734160735045647048693084980438448554725619475371159669826235816992383720757181645185232978950921028410535741540962872625790169060066074817193952311213878696836268882078511405940101529095314371941256063348568141638492071719674799500964929168214105038395241477960094991093802636852601516115084514260378540983143547096828552578919180096440755,
  975071343911916223962424262046650886067470197229595905634981966458107537293551140029517475076436492213990230987548331560024963900867449468349397277542434336093524713409364365616492412812467224284213340178896654009870740915491614657575767661783410886763753672783627915378043964272881405040581788966521754263741864981627689041633939412614771012560458993357184490633396613416572108571649103962969081812340008951542717,
  585794771079086502684244782288319556445767806653433105794879408996420636500764309339922684981819071348873747187750123936106854847471355700567523041948117675456741769589077945659708680813594632118784880109651033898275107753258262044116899860113759893261439028114803885570802698712364894437068534892511561855045379304485098836187635787127651559103220620764660079348705297410705031958699811284571418528173093728639144,
  1034245945515016660914417713844712175657826570778008082469281580938413393140838026560990072805900139645065429566650588699503605663187953092453627474376969424192354803819992298922061808220010277061313622624227094891253552807705363730661953593261984922997211728266760102709833744884993082238671966430634052538860216934142409238513348613388899817426730639630685603712945033141630674579002791751895933896733690456109681,
  611783079359841813858854855458054651974992109743628852980510917919812782855997704697979408812292205357742044853574584902573341286910834264332040205940801506082626301996147669695384189498151712333159000985071058991564832105431556142669424082799411394527629220168188637742489617536633819311211812345188399784900167424142474782901734410709343479743985978189803996955581976531719703722459009509708629624554535871192080,
  564946325168166071397580477339291900362201401830205610800293024715865585208149874716143410802627063041006423112796964950481778707679292064873569322596602319842212980636179411715361281583078413459931616597967354858828022562279714845737314517166184768278100909792860977028429857768439723574605449428606171359942198210337740830094100432441797189804479897340789854112886634877524139930341093034240983310710640937458519,
  1148624737889577071233795469000766282669238598412088532813178375575223061237809769504791546867640024797273987594150564497924468491886139165314518221746679815718092234721586367398181973966331419822787772122765384156246085071123269206077143746684428093734712925733587307060953420328083889376851519127344672222976804974428849446588047447435083591534586145451341306525445188218765439940640175152051142540936543033282674,
  623429470715882410231135687431718105031466501424064980868572819198604549288656740436768819902818102900409360984317733109662707537016470731689061894161955550731226285431225664660919992819254387121741973389393708443030418344394583781293238605891097198209135901981623575378236118175606158805317547736607698520467703303415888095053509821174912687964723951920129009460582481804326878956561388463491629469393517463603470,
  430003498420567627750675367893552246717798878926156137332756532066856866116199833353533638189081920884103990199086217594922924051039585452487202581748466845097626206888084548029149994409562995384294408565100610517363649541877190659707214357765246358164594903914563981479932906987706392678164705822605847532349442542363817552284506597815423159629024258190081169766419380906117378108705787771652412455589195621074779,
  767638725949921336239441552179963194131222690865692672424597604553578313035829414475768967335557062429556304910106074951210663734825002455131658140050363242523058439600108129394060818141031285118392674499030450246178070601633102589776328114538247573969024131086509663161796080825460931221280040150105807180508193888998495323938546944014519903682005128839154182824195466315793926161117645113448635868199718329910730,
  712066123601018638642554389037151245845758601132722238407582155218328026225733796518428470192978607396078829472921612530321744741234098941619329033370551332054713239841993070087303390707179554867020914877461490708760867882915822174693137001379509367231725118949697589966208642730166610806730425772250394096078813924795122666327643962613822384700852727621627013531699588628394712904847281012124555082345914896812896,
  599712535065807071575219097002557038446272240806841539033593508895803535100944177944421650863282171809665457212856974322875903444849027206804509987087905546344579738048090683965393106595974248410286176891340807766868767875345208242050878824482991407490309202006395269944469164977653680396773374530969281879086648902175411141324075833157478220126073558997929155573750181464388904797578287149484387016322623203401474,
  541448057415536324510137513447819909882950039568974713176537771665357660939754769003849706190889460323853942191164416564647926567354998869008089234089407861412465357059038105250805219229604719473056581251253045464972106906394363215441639506490026458484222382243273391115388508452404540056938125904226595463409504100256040273959951941485379909831336653421017247334051671791847833784284479324593137199143198144473426,
  573058347383097262129580330466029614133514668490752791195660338519318305619454847318064443191760214670692130676015226594871105938851982834799255231368510828075389966359161336288173095426145292402895570889157402831721723959661311206163246173466519028204586540931234378336184170289572062463811813491109318793009334511367669377548745859529605391058501018804274321254435379996046438007355478835925804360430625967186340,
  668619101974486276865662055867795935447661461135957551278147751777872909056458188545544542137386822835135139390561732076980310675583332286560412274771948694692567550431447801312685840563085581911455683902631067968508664417914630515007110878390126398359126525792372651054359624284702966412679855682406688562943605949204992784566582512800889670217176990614781491736225469921534357373697491760742284919569437361613934,
  697716404356746563308541362333098501440217024814766105428513135726605083401117094883947656866280876434208814311887946745222654654778591264026287026061410830095396225701131339433754880750235926897861849120394149377937852034333848359574345753784279861322396995484338689194076641462039205457203794925784655896411304041579745761926961842659687593031277827183339228864753574684630758066577512365514370527213477959231234,
  645077876761552514020197586819123329902901466737993533142928379476452272893403320280448207578187729869379374687223558368439422322472079635090076381530015850777100308301980711364034989805044878520260865553947634913509951317085177986796279662674015324769397609437524377326542495021754038509695535928624523244526993681202252245193139834247156906732738298689513886794825548685485355282069191938087391805136696724760243,
  442670319567077311805037683674366067109662185275831547307406871839616418877843764326493391448795198284412497364079470596566004168135959744418757940240855079859205461227095469385980468762912826820625183604594721211264201976532379073102144823929947843699351810304332425992914694786633103166699680228682354648911249841581975700778691772307266701903591575003593751009636426020909143713943441624148641821284940030705170,
  1071551738728959347125313186485624215358603286293778556105964725165992125741721061585146590797819816939788453405534152151637387579841259730351517850655085591541411017272595966418052201847944670228004755971728663887482969149057098893818002310661490094235043630024024599268392487146412370486336646416641925607625175787673146291246325738928445276507264550896207767789922843633348538700808785371221612084129247293637937,
  327719812232774941025338931361818669966185410188704480682511565011035508592099709867181442392668241046949057634614719147234470411130999580472928323587079239616657665643417459917845713922447002150839197406898993304982132301647985454329535945868209498310042808432440867109157636955433303316742889994009042247615954537741404805077971624134848628385923327579545333657740778792688021216264939486936675814203916182716396,
  534545047136641178435912168346904241934427393010941129982415317743270044305257267707457222453536916104462207122292303135144597773175706114667438266854205674262570705600563028844072784045453712469770752985325057664610412661918970938485123635139178114202220536868771616517922751920512768271181078638061758220029293509902762377054739829398375931389812370924923994726434189521022634379358401656813674639810785047076000,
  873270704508393207472079751400635928924995539583696377479639628555324060080559288622609591367514299760090333350510845300474596898419237678271151835818910750840989021485279551960966357760894257307315360727443114199692189126102312428701797516320429890513436817633083019636879862853624581678260053815572736891838364849518784721423465763076274509721885900097611574607235132311871517001018258560302481046407905500069769,
  587329513253761582363855229520359229084203431037059532824228614855806752101193825854923517887721292881006309109836548539050885131651395002433199843897662586892324349238989772193225394151879298171136451919672401704245699643355072162982284860307582621762652311412017569683664884483279414353121124318474979836379809702317939062891721322253426762239313798415152027693381729972485899468356302604659950353521697175697942,
  766663379240198315972103273246778893263522140952171777776326881445449023061678572369634536581082878634476924947997467755621596648092187582105427164668791647412687955941014147673766198340243613091934443614395190825527936565106158324180381847380926657826787270854821970086360882132122833761512640756991255706244984178330579927502524224262294780413324986243785632897089315951474081478636817315354453687061210313868462,
  1126693779774980534378115740558366489875210614341103279673694630830688248486541547074144689104940560119058820821349347215580724738518403036022038737810973582749655757026521188850932867446258191608263444052355187702619001582559697212628146900720638257025256010053949370643266403331529539099302653447165344126752973617327381886512207556144287442092692778643889852029827047110214595160452450668973127603281623791972753,
  1145307789781770406029154118324565095351246456314499956339228012403895892594581804485691751115020393886975401578912129733023884656958108115011360936559946923905353389623198191794107210865778941529116550779315564680217357060017897067873056765148586462783682613137652354900408622972242815494612949120878464065395651319311137450354179670304430276745469445685226334056723038475534524325427435784822246249939329319291357,
  798864022743757165291606080196441206011385802142201692219621434671990221099966826156115393447832073123950603890745917229752704237539343960431183364144136030765059252522900919630769603860561384426341605142627483917529453531867307206808181454890736564892032427226057301649799939359578141292234272601753489205934729911460578015944548563364233562095210180728561738436219540662513568795047717903428697359056300087549008,
  856695697383027712110145168157824237333148878088556554021988176891918961651335380777428337886281888964930190696728673013246730028587313991952970899529471322888312306468707748238945689749920044527592708324753194426128979056293244493047453288752334537139819996735571799839297499682439553782333324121542540262613839010579576868280680810228523927618916821599740576683728329128738372506544338427789719295833025694146275,
  532200238644087530645229015901102536197337945369956861245745527126587441399538235657374843572030483610467424937878677029310036620623584572349318117243112416002650666257544549818538504313589425725178636062921383518934869345940411666189762360605212946329395613485300821792382502654069570911515081982382182067198961251417239342335024735197740324053307399597957560846043345516260599268366591108528190101807269033862893,
  679561733303826206075928835525202209118358485986111258268656967667137341352173217017288505396282299947932028368156051821118123071937704530076353636381504490689094448669105077388882451213864036809648724745994596868254560685858654641340161503184223793968243528534965946986431322658648632485686647552438646287918763343424906390397060972327924994537335038486997839367782852082237991209144864127706158403760099995288626,
  829595816926987060233623251059546565308837548440902387730102505751892207695818066562446807257357653567979166342017973799024723875416699385733453790499741361749718638203852887855271198069018550324763456335208765184769988685771317810925189480922142730693571605175531799050689098812920551806423400611387106211552694189398769311697884153077066678085364824843734447295777269745071760782502923318293784039909805625924386,
  390033518835782517433421423334672366282969895061113562364706271290871162903796080131686045793048592777194404277365249620099125658894997532526543872144235688897591354064641815836282130522067572364062591090310057085302032837450131477571321028304616415920508159308420630436653748075572163735826031176153088428179112160842300735447311064254940536455293421851673355009271832678308556754816939407757689814357583665032253,
  3979091379450743029077824397321463271114024423148569]

private def model_packet6 : ClippedChartReplay 64 738 29 4 where
  core := ⟨⟨(182914584839/158103100000:ℚ),(1841415930639/790515500000:ℚ),(877/1250:ℚ),(1214539253593/5000000000000:ℚ),(210745395269/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP102201D32000N64 (by decide) (102201/70201:ℚ) supportWords_packet6[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1505603/100000000:ℚ),(1505603/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(487158108727/500000000000:ℚ),(2944779/25000000:ℚ),(1493353/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(500000001227/500000000000:ℚ),(6642359/100000000:ℚ),(1505603/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(487158108727/500000000000:ℚ),(6590717/100000000:ℚ),(2944779/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(500000001227/500000000000:ℚ),(6642359/100000000:ℚ),(6642359/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(411757871227/500000000000:ℚ),(41939211/100000000:ℚ),(6205533/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(500000001227/500000000000:ℚ),(1505603/100000000:ℚ),(6642359/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(487158108727/500000000000:ℚ),(2944779/25000000:ℚ),(6590717/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(411757871227/500000000000:ℚ),(6205533/100000000:ℚ),(41939211/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(411757871227/500000000000:ℚ),(2307043/10000000:ℚ),(41939211/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7172569207833/10000000000000:ℚ),(29461181/100000000:ℚ),(39935327/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5816909757833/10000000000000:ℚ),(50409473/100000000:ℚ),(17813039/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(415553868821/625000000000:ℚ),(39935327/100000000:ℚ),(39935327/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(500000001227/500000000000:ℚ),(6642359/100000000:ℚ),(4858157/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000003593/5000000000000:ℚ),(4858157/20000000:ℚ),(4858157/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(438558393727/500000000000:ℚ),(15609501/50000000:ℚ),(6205533/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7163136532833/10000000000000:ℚ),(2632971/5000000:ℚ),(2663311/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6308519507833/10000000000000:ℚ),(50409473/100000000:ℚ),(25793883/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1301257561557/2500000000000:ℚ),(45458273/100000000:ℚ),(45458273/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2058789359209/2500000000000:ℚ),(41939211/100000000:ℚ),(1402317/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2001653740459/2500000000000:ℚ),(8341369/20000000:ℚ),(2752187/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2192791971709/2500000000000:ℚ),(15609501/50000000:ℚ),(1402317/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7163136516449/10000000000000:ℚ),(2632971/5000000:ℚ),(1196727/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2135321665459/2500000000000:ℚ),(31013411/100000000:ℚ),(2752187/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6976077389701/10000000000000:ℚ),(26200139/50000000:ℚ),(4728259/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7172569207833/10000000000000:ℚ),(39935327/100000000:ℚ),(29461181/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5816909757833/10000000000000:ℚ),(17813039/50000000:ℚ),(50409473/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7696276507833/10000000000000:ℚ),(29461181/100000000:ℚ),(29461181/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6308519507833/10000000000000:ℚ),(25793883/100000000:ℚ),(50409473/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(120474781939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(120474781939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120474781939/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(499643200269/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(120474781939/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(499643200269/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(137201256109/1250000000000:ℚ),(137201256109/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩],![⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(499643200269/1250000000000:ℚ),(499643200269/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]






























































































































































































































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

private def supportWords_packet7 : Array ℕ := #[426593687616394852515740631444279205184152532684223505842238810882064457926260366001996871995748942444640848019916615946863396268399805488128584415711795319591487375483017860111112467607684673892997663783892181313440149889836776695059766135411607347184740977440296170682232461863297998705121896180082984256787986987941856730171384094647192322831594921584692433793830296472512472206578589104007153687455499763921664,
  774093210839744472780968690421456822456064003723531936617807219421178888705492977211617947372208916436114604058025355971151549975278381014115305631859573956713917742098976407585612190817602054427812831020714097204048877871505602866882788232884540091240941201243420705448852505274567651737878505475481632730477995812719418347846776562028987062550937791446708103002938882874448100674512143094141962557692887849719054,
  874609835104356087912000689505523405628087197769580611121068671126340254672568816158017184320819220374102823131056895059068076376826102742362728603859789277214450274067005986926570793785979748097849786327944795374572738580807012661271857577250632887265801458990126540403378525673432800770376446931599872657497542548707438060073707929251727662702235231912162988533254481590353898806740254854715905376743537577589859,
  469136667862249822593061372858860009049699468126707655815554927387863078922991912817967824564718511400015159529519731887085887891594773284425661450533635010934357254727748289883411219173627503588713004038825320242860866112946266530361298991016661251947347008500734338342770174994316676919299760096867736070495064124221939335200398810236180367602616815636929057596551721789765561910714090515827181081486784167161467,
  939958097537348465289153988010250861088470460627497279898479277096719373785820342477940153671375652533236067032478791209849980819592553251464738786945446262162941062762892066755878998764221734344693254724576192196642831388806212926962811910562201172540596875309884325902413184428804773616302265429674434313457672020855090587056495575425214107461533834670560572965464616985739102982073673570922853511209814703534606,
  1023517824503385300578854873073337650642343214629722989353559717132008530722443400764007097206383876336855354799290607362421651506829418654231496192824306849351333661398352866031215616472543662800923207791641337557076906625507845280577277421859199824438741133737672458014481714896964888720762966202321069243897220893931192808825880699262607929854921458997106319437141824741984097424067056638163212951647760883523116,
  768191528155394896058392283885800773205928101352549751874107124038016782502974712241121818027420041347828165506353372604356876749254562876721600324324664281121028188064185446191124944464284803048455226232228244209429145506993718935347884187891555699344796087383975758616158900091295661710672583829807592344852827796591106175070330532128159563827790316524887132949918050905293128388508298702152402487737055154087664,
  697256709064965690535101915229184872420807517017395210658456993802458871864301855365494802801843557586182849238352304706460101968654895383111860177245021283186940252087839956566681869263714050263396585152085917309385674368542623792849915620384309913664601204130711842182281328784388099377258565594127441049983177416973807390843101590312672694526086476432523699556611268362636051316210111441443911613766624734089989,
  1161487243179764718818209624277461048756694645080877662891575363339513259078086120800452854536766533173352168376089310126436213315747142330441331629470396981118682174906164233508775480074081107282957656344947352950090727508600342743350228837579164709681082576820146896985919599526463839422512619751507666498181745816494619927473213876172405256302310516017026820447172672558021970547430004015912072173408444972771752,
  341388434526581307507532131799878925263160754689860135428890568027213672727930591633485021857437410301441552168061810292224761032665669093645933105781399025154777407983427812866841032419044348312002028613859031528238988552884620615733490044127803576755055250785466778459821189527408458715198638480081240843894916829858998611276162041860979518078386998220180509458514102327802241004708875532495264242641640069776309,
  428514558850128874511969034751345076354758092772870195786915381346660467158971313044618326217585469665119654469756221786414244843465398519497598192971197106342800051213226870296279097057691392020684190511973925023877371858742096298665111113792581754859354529489583454998658922933592779576912342885371432410009794896639897727718096925822946562688794386176669707382449499491057818682972933711189980306790972308544638,
  1046183132436070408125260407759265468500302925636342998123886754120871740626774636381046195373130214424488232857658326276828827363768923892950772160632623206440062246311743509569309867108949072872961294178330147892783678178237212274843418569285619623414393875614877577645828327228853132460847368450699080583372623069008104393853184487574221858039052990485838339929853884535999575435444426487356011456673026700804714,
  1072382583473509902509992493006958710125420834379305577830366862380152085088375977393948142297123454544989074073886272780499492750553508415244725126154906559984202669182364716828782975667350833511219631213213282187842448743914776173416844711355325160345471946452453525490187997659271576859997149630362014430218050772291128271139924801301669946276859463284062449959386826223291696417869630601055101594895771364242890,
  764484667180400865235756841965594947820650630792262893088601122093993996892067300543989942596006675303532377066400114362971479133605254117625293955422455165441906199885420073848436518685598984933924476676261431390567934283304582008383657830533464682917487521663009714418336536786966731854121729805850161222506836931999185106200648975441692965003418759570796075556313614895274165981870483107864175017017794454906808,
  720608430649049879014007427678901393108643506314562744450348493792893718661547640810568549878273238605719678665768747184302004686688845601404522404073959726898089717944652728024032292794420446449672787893456918961082275780900476656207992351273853924745995647869454170572798198562518506004330230009852514365353447450759545079462020173499134840963314082117997694869993336061813162383986263482079910317909155912057268,
  1097846885488933205591285059707678614486029532212925780116716698277094314067347476643428721078716437906925465840314197739538828471498976481724990684401768092596893142203633408666558239128787284926875410296844359259630917121912216506839189080827716172573419104513004324467896241878448303214594131594227266167989305988851923771710855695031173004536602724578350320539950527817756621847077208229540872677260130469781025,
  641450915400853549398374017182847793973856708315558274304304313371758931866990542208714670089958511656465561694828236170045841981062153528268107678242512717091134011326406257632294261923478421568501020286449057136798990196420961738710662784584841589358146687303313003031442321176751771581943224983751407140510778264711329484826340661165518561139999649435759472185383337004058542413424123259600237999909268325793927,
  937322824350044361156789972124712363452801780264739715773511932226303877610659856254602115173164427814921281793857915532015572173338882720626283375130225317706314743987553584633669408024461899194699171875538413199236911917525277392174246116384092714003464005768057482122572135271156325936849030495004927262359034870503845171010238122193115726070342112404254760785865871788626337748893724865451218984906193712375078,
  1172630959007728522508908958269848127472021515146014684334606690577355857016467009367744410745437031003833759077401957969927178596303946136038867500698844711534244311107116417402387394176026598166478470750852584369641712443126614675120576845822955922375574593138058269902045133662724983920433992251222348800577028480700041259227923935808986474192914128256305338214279941126991163610211123288074396703031900860007306,
  880799168962793256908824440143918132621861843173942603362633003172260582587953682810778609020035283959865352596112655329154750269832570961049398770171672710924714690170108706221823956775075184378943586039930359868466195372491804634811480542235217883923046830045393695006198937053066085424487058015746188577358863277647561756861265595778660148057984053296209999880866414105860781992433268117139190784338100647478850,
  1172011840033234757746484316316275060246749289964083973925425401101157320363326841242621733191748996108528059005497545665002100171460482391003803418374675781247251991182002007337332334735750462073493129624454444439666451624081810320586096837953284057985064025430481272947654273493906282689811132805020143231355301136061775670562351799407527977793214552638631510805015756751162685200235929705341706274019947213710694,
  843230519447384862055312200419789240206392298869678561716448786779242343705108442153381963805734160746425248347029112083849890919916371434643369606354626915290695548195316878801155592834548182588914148623002526897284343430224013890866174033272488261144318586720664908961616667064512782006993685448239853677080096391469056929372574090072485539126928987175995217119760678608041123391417817048762322466318548799733371,
  772654484440401294931421165596058150799157304562055285568336716334139788959011775683409422269114605100016428800201262294866288915040383047561677250874167725668426540548426894229369123298201031973031257665066649574165309749247449532666028083309591395204725472008353457222080160281206681119976868835870923077232870699169401312393507634804410883334866123781552200172361054244699806635145350754480841265420861102069370,
  728280657767975632952532049861052867655744806256703243004850759861274130587008455296212119471720272921629960098342419706458858589473903715522911850681815197269539061480774586849262866236785262094348463427456789959101018346455375781493788093112079689277683275133314108086917390869430690129493736924128061220220951412727508535532220587996346982604715009176896328221630040752315635179150032695186359462004248556225499,
  594505822434300977366619365669259942275145896240387852930726978987061748071205595187114892815264657389918185721150571967181997287173101988933350347318004894481223169671480540983436659421603626109367795244739556485908256519157055882861850840058340410523436373280172699243047422902336665252653086522733335121248656500019865418293363550967093361228907962769078905095458972603669721556335628107698289575753614983897033,
  1084487281173620910266979063890147878390447323428944935475998279596319642765564409633122954555744355312823118494785568921042547709322100876022540696941063179350603742804866795704710493667503931758167657589280985402578673670861243729653346554472025084090273344271333127476352157336085870240196698845364606920636096502942723161667130966780449635000236080342054151417579496357974107326882302037966852939368573162784998,
  578099344761092069594813103308006745984849614180361161612133513636150383203000046650814332920634407338470858313085438329914361109915582663886009508265020097622430751319456724410900186240364315229188014026963918009226283803274578922553774798244429318219611603678817597658993657297836627218576012414703034061393411795768230480258821325184777238075524201380106848685185419841339007430453920368071417397542191080442028,
  735276390475995393117489454575504740912144200037759310425640941276546383247187669610271833098031689329400847329792256467266674577719264782102252161779200783665028001293792275703828782260278724541776801411113918076212689828643846868367609367706393801379037151331895932270574462970553548746644848518131209498517520086021911286364666776240191516095053008621090316277447660802908918436660739738554528329630624775556935,
  1035286482107615479846297583426489801937636338756930586414543872024447958275472563114581093369305930225335759230185763902659028834447211996600470754604983955058064645889249917309948713546860126211652457381916826460263847332364229397280502865350775384861480363319715186479361629374171635076507193183485658207436115931169452775211085646243974935291683053053780163649565926321998905319475901420339172536715932232728513,
  1076338599036252684947755344402636351347427698603496827527791810936790895595526524450659919899802171864601073138282177205852066757604615331825234380427191102151535974784298607929681718952843166321284199408490079550490199347820177025112973535714491029942241868663477302502978869168993776535953115691289755775663946350667592490097254293587573713752273652461781414463438145743368953071969020606651965584366927192295325,
  896247638024104971337506164588228902004529685389317886109877949342455298897883182292912135158015468667715507084681782201852301497861689802451349633996162328421870982646148842901129706569679490895837094328773674871789838565287618475508662428591241855755601322727037011531813439648405788486348396410952766776762420056804353221613275022548073165363797788820922976304412024765516761966241331722590663841997970798858050,
  1066788703784780616691274254394241548774597456866279252065979387581351935476177740246352317076536780049131153340034165066087544293426292206243072528064408829463752221587332908597347704017201004816595642644150266482798099098172288533636875786352001241999311101583917324852667070781852293530943518637734225035997207129541013018273457106608083724552155747935702789546287033403247765799090096315995173188951764186812117,
  583239072261991347774967670830642546904686027175572050264617603621702903643260124832193106279153539502851947649296592908616042626317184711741643504245197092139289467606076853181344527035625939128806630796401235656291241899158320609910226603004338345961099129926442986802568198673526665673955529886401576761637711464102447434227785245429984149000854002934715651079974353945932922090208625434977770196440221151603152,
  606413735884550702094600617763788270137542884064413538681938461188994937146663285816320039689383524567022587978357021763502526361781942243535817151244991033890235923499701176975939080847593008500389207234087996586911509719433482141392845392095321341092194286488595038091676643285836591002136379209876514829896225096677630195498085084666110602217582956334471467815144480096997222880979529853498212225626558508445951,
  794476156380651795009415936234296073491193003046346199372454665013579785427983624194591624983396415681676406862163540272894567100862290280690545610208115064107029314076652732598938890932427441778634635198131869933465996208252248931518904449534751145079691585178685320885787845810416555273916833339503629393402000144356460084134606730369204340015163115431952214808344870654653455678547514058641587544975633795958589,
  1110534016845784320047153151257012889936704912985952661926640619384045062915867758911925207018793446152533717667819588958489606975885837872516850017943565831044724420205303297971157511908638493732479615053122612943857569700844898992952543122216780295612854892916012248035411770911657587265033040874210111261489944239915761237423924357061988795278086593703240311052202920246772864651616078781973861891787549562540823,
  760598826631000545024936500276700427984775233306720911594073709594492272334381977593941140519862134276032433360296151641202143172514918132583778239003241654784850086091199985205072866189955614465949591424768341348066451151457307012158762396608603824600479808042205587094401220528481595083739478596522789597358645655408794117438944055218153045504832464153490471724756620013179317743355082158863746851913886043346305,
  817822642600900532746219110682924052094708755611482192867153823766026620343271698854473786502590684007841773092542274518511908962281810457176698339008544320549261372113364865935338612637160350775709489868197138083111881911115520130375332125272766620768206022528747594375695295017860658105225540965840568090496851311495625951706761550194113464175098973956261320247527512782659926513261543400757203723271301617240805,
  432891132641297671530736425293593027487510114839865473715466518781419652338253684709886045728689369969412893100592624458284073162013491160729177242870732504163007237851647020731694997944271712301240227952260642346838295799421577070183935044744938587324248496852030716778141040898952354208937517846979163351543002019332770922368103418354404052333051070217272156717584164240025200502733166788485191212492222415124928,
  822622693897392379906599740100826023525115444659984893996618082901668024330034699671618347113011801466185632648408385379966300135354624848390572078480842555797809922230094226791696924947794550680834160599893024783831518564642271727330405601826449287519170865628364464013192773570517005560610086996194070575875360897030619184315339263287026535639596606637526569827847464054880685115807960767630382113393710589170866,
  723662966790419530420618596189962421863808944086058710594900360367051052104667422904135437411270551106092587539483192226203471036897003828793001199663140311179942178813452747560152777783639884553571463461507876990454853420396782990692153970854619548254407938796321470739030154600638396409245087233490795625506517370994818886522786905142233674006700473934593382413689753716012168123400586215771209489359514343178102,
  1118829074479809951797483792799646084387392151076260692120046161276772718784998491203030795624933332669764119002338401524003602125035035497191018182777380282959588862778242710416078023693500822387637478738443737161950192646848548519182174506493255504250818538824239063013749847378124173261212671166823283347490755320072545766151402876081357549977192059016933704044930909367814264494802388635553585631170523248238300,
  1110674924360816973353348936316686006744021814215343426068692002487854522023073765273655542978149138250902006288689940339973734180533229035646144613379273965689003013110982176308954455718762916529093832254000906698949599738587636857694221028131776458246963873774686346857710495720102295664347199105911352449701501270618233336159821304643224047624773097372715820778395188319087054252537689164444732325117218856773729,
  308437814797197122954106124052213987831111076697620711384784926212249801003470]

private def model_packet7 : ClippedChartReplay 128 691 29 4 where
  core := ⟨⟨(11126713383/9600700000:ℚ),(1227102615813/528038500000:ℚ),(877/1250:ℚ),(484763396349/2000000000000:ℚ),(840877669317/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet7[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010531/10000000000000:ℚ),(1489819/100000000:ℚ),(1489819/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4872203320983/5000000000000:ℚ),(5856777/50000000:ℚ),(1477789/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010531/10000000000000:ℚ),(6601687/100000000:ℚ),(1489819/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9744406635531/10000000000000:ℚ),(6550741/100000000:ℚ),(5856777/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6601687/100000000:ℚ),(6601687/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8236351703659/10000000000000:ℚ),(41874653/100000000:ℚ),(1542199/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000010531/10000000000000:ℚ),(1489819/100000000:ℚ),(6601687/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9744406635531/10000000000000:ℚ),(5856777/50000000:ℚ),(6550741/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8236351703659/10000000000000:ℚ),(1542199/25000000:ℚ),(41874653/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1647270338681/2000000000000:ℚ),(11512143/50000000:ℚ),(41874653/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(224220636101/312500000000:ℚ),(58779/200000:ℚ),(1246243/3125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5816802778999/10000000000000:ℚ),(12592513/25000000:ℚ),(355741/1000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6601687/100000000:ℚ),(2423817/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6650546553659/10000000000000:ℚ),(1246243/3125000:ℚ),(1246243/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2423817/10000000:ℚ),(2423817/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8773183753659/10000000000000:ℚ),(7784503/25000000:ℚ),(1542199/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432537516349/2000000000000:ℚ),(26305647/50000000:ℚ),(5294541/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6309095465801/10000000000000:ℚ),(12592513/25000000:ℚ),(12864123/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5203474565801/10000000000000:ℚ),(9083991/20000000:ℚ),(9083991/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8236351684017/10000000000000:ℚ),(41874653/100000000:ℚ),(173491/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8008822703659/10000000000000:ℚ),(10411091/25000000:ℚ),(2189933/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8773183734017/10000000000000:ℚ),(7784503/25000000:ℚ),(173491/12500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1432537516349/2000000000000:ℚ),(26305647/50000000:ℚ),(1184341/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8544319653659/10000000000000:ℚ),(1237377/4000000:ℚ),(2189933/20000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6976452009783/10000000000000:ℚ),(26177151/50000000:ℚ),(470237/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(224220636101/312500000000:ℚ),(1246243/3125000:ℚ),(58779/200000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5816802778999/10000000000000:ℚ),(355741/1000000:ℚ),(12592513/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(240611692351/312500000000:ℚ),(58779/200000:ℚ),(58779/200000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6309095465801/10000000000000:ℚ),(12864123/50000000:ℚ),(12592513/25000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(119440630791/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(119440630791/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(119440630791/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498750126251/1250000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(119440630791/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498750126251/1250000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(43715558931/400000000000:ℚ),(43715558931/400000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩],![⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(498750126251/1250000000000:ℚ),(498750126251/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]





















































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem signed310Goal330Tail0 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    : signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1≤(1/4:ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0 := by
  by_contra escape
  have hEscape := le_of_lt (lt_of_not_ge escape)
  by_cases here : p≤(6201/2000 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply Hlawka310.signed_cases_Tail330G0S0 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(6201/2000 : ℝ) := here
  have above : (6201/2000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(19883/6400 : ℝ)
  · have below : (6201/2000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S1 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((7226999213/6407700000:ℚ):ℚ):ℝ) (((25723389271/10679500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(6201/2000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(19883/6400 : ℝ) := here
  have above : (19883/6400 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(49807/16000 : ℝ)
  · have below : (19883/6400 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S2 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((69649666837/61637300000:ℚ):ℚ):ℝ) (((740528808237/308186500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(19883/6400 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(49807/16000 : ℝ) := here
  have above : (49807/16000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(99813/32000 : ℝ)
  · have below : (49807/16000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S3 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((174800353073/154401700000:ℚ):ℚ):ℝ) (((1850560013673/772008500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(49807/16000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(99813/32000 : ℝ) := here
  have above : (99813/32000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(25003/8000 : ℝ)
  · have below : (99813/32000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S4 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((116984359369/103140100000:ℚ):ℚ):ℝ) (((1233198671169/515700500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(99813/32000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(25003/8000 : ℝ) := here
  have above : (25003/8000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(100211/32000 : ℝ)
  · have below : (25003/8000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S5 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((8006942047/7046300000:ℚ):ℚ):ℝ) (((924517999917/387546500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(25003/8000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(100211/32000 : ℝ) := here
  have above : (100211/32000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(10041/3200 : ℝ)
  · have below : (100211/32000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S6 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((353657822029/310654100000:ℚ):ℚ):ℝ) (((3696547985829/1553270500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(100211/32000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(10041/3200 : ℝ) := here
  have above : (10041/3200 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(100609/32000 : ℝ)
  · have below : (10041/3200 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S7 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((11833673133/10375700000:ℚ):ℚ):ℝ) (((123167465733/51878500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(10041/3200 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(100609/32000 : ℝ) := here
  have above : (100609/32000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(12601/4000 : ℝ)
  · have below : (100609/32000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S8 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((356362565951/311887900000:ℚ):ℚ):ℝ) (((3693499958151/1559439500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(100609/32000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(12601/4000 : ℝ) := here
  have above : (12601/4000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(101007/32000 : ℝ)
  · have below : (12601/4000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S9 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((44714367239/39063100000:ℚ):ℚ):ℝ) (((461496993039/195315500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(12601/4000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(101007/32000 : ℝ) := here
  have above : (101007/32000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(50603/16000 : ℝ)
  · have below : (101007/32000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S10 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((119689103291/104373900000:ℚ):ℚ):ℝ) (((410050214497/173956500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(101007/32000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(50603/16000 : ℝ) := here
  have above : (50603/16000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(20281/6400 : ℝ)
  · have below : (50603/16000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S11 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((180209840917/156869300000:ℚ):ℚ):ℝ) (((1844463958317/784346500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(50603/16000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(20281/6400 : ℝ) := here
  have above : (20281/6400 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(25401/8000 : ℝ)
  · have below : (20281/6400 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S12 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((72354410759/62871100000:ℚ):ℚ):ℝ) (((737480780559/314355500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(20281/6400 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(25401/8000 : ℝ) := here
  have above : (25401/8000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(101803/32000 : ℝ)
  · have below : (25401/8000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S13 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((30260368813/26247700000:ℚ):ℚ):ℝ) (((307156657413/131238500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(25401/8000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(101803/32000 : ℝ) := here
  have above : (101803/32000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(51001/16000 : ℝ)
  · have below : (101803/32000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S14 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((364476797717/315589300000:ℚ):ℚ):ℝ) (((3684355875117/1577946500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(101803/32000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(51001/16000 : ℝ) := here
  have above : (51001/16000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(102201/32000 : ℝ)
  · have below : (51001/16000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G0S15 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((182914584839/158103100000:ℚ):ℚ):ℝ) (((1841415930639/790515500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(51001/16000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(102201/32000 : ℝ) := here
  have above : (102201/32000 : ℝ)<p := lt_of_not_ge beyond
  have here : p≤(16/5 : ℝ) := hb
  have below : (102201/32000 : ℝ)≤p := above.le
  apply Hlawka310.signed_cases_Tail330G0S16 p K below here X ?_ failure cut hEscape
  · change OrderedChart p (((11126713383/9600700000:ℚ):ℚ):ℝ) (((1227102615813/528038500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
    apply orderedChart_at_frame310_of_constants (a:=(102201/32000 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1≤(1/4:ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0) :=
  @HlawkaSchatten.MiddlePrimal.signed310Goal330Tail0

#print axioms solution
