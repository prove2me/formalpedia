-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Off01MinS12_Box323Off01MinS13_Box323Off01MinS14_Box323Off01MinS15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T16:02:11.184528+00:00
-- url     : https://prove2.me/submissions/e5fec028-c21a-4409-8ec1-c5ba105d4c36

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

private def gridExponents310SharedP509D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228697150141, 10228697150144), (10459013079685, 10459013079688), (10690934458853, 10690934458856),
  (10924448265647, 10924448265650), (11159541774312, 11159541774315), (11396202544380, 11396202544383), (11634418410277, 11634418410280),
  (11874177471452, 11874177471455), (12115468082989, 12115468082992), (12358278846678, 12358278846681), (12602598602513, 12602598602516),
  (12848416420597, 12848416420600), (13095721593418, 13095721593421), (13344503628493, 13344503628496), (13594752241332, 13594752241335),
  (13846457348730, 13846457348733), (14099609062356, 14099609062359), (14354197682616, 14354197682619), (14610213692787, 14610213692790),
  (14867647753402, 14867647753405), (15126490696872, 15126490696875), (15386733522332, 15386733522335), (15648367390699, 15648367390702),
  (15911383619935, 15911383619938), (16175773680498, 16175773680501), (16441529190974, 16441529190977), (16708641913885, 16708641913888),
  (16977103751659, 16977103751662), (17246906742753, 17246906742756), (17518043057925, 17518043057928), (17790504996654, 17790504996657),
  (18064284983680, 18064284983683), (18339375565684, 18339375565687), (18615769408084, 18615769408087), (18893459291950, 18893459291953),
  (19172438111023, 19172438111026), (19452698868851, 19452698868854), (19734234676015, 19734234676018), (20017038747456, 20017038747459),
  (20301104399896, 20301104399899), (20586425049345, 20586425049348), (20872994208689, 20872994208692), (21160805485366, 21160805485369),
  (21449852579114, 21449852579117), (21740129279791, 21740129279794), (22031629465275, 22031629465278), (22324347099421, 22324347099424),
  (22618276230090, 22618276230093), (22913410987238, 22913410987241), (23209745581068, 23209745581071), (23507274300235, 23507274300238),
  (23805991510108, 23805991510111), (24105891651088, 24105891651091), (24406969236973, 24406969236976), (24709218853377, 24709218853380),
  (25012635156187, 25012635156190), (25317212870078, 25317212870081), (25622946787064, 25622946787067), (25929831765089, 25929831765092),
  (26237862726666, 26237862726669), (26547034657549, 26547034657552), (26857342605445, 26857342605448), (27168781678763, 27168781678766),
  (27481347045396, 27481347045399)
]

private def supportGrid310SharedP509D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP509D160N64[i.val]!⟩

private theorem supportGridValid310SharedP509D160N64 : supportGrid310SharedP509D160N64.Valid (509/349:ℚ) (509/349:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[949668338746209030320804272750751963802726275648565015661063932710089076862068332723545058407690319818216451773066929348407170346032949016421456308066778105887797262772539689210765926568774120282218290422293157529154006366111450839111066738090609702295155352715516541374878132568744255731249185072588656562510702554907429943075763328061003635691673746827383363498357690595316708450008967661361072139676524374338382,
  954293028612350744363963817733937579513439478327208805902950518243909410846208693023605489700097262873943456603134663636302366529248997791095731117415925967767061562872916042694289142265853472725074823021316720245780358790307797201142091603554166715085886779187364623672753435150798862421822923289003315648143998327799914695225718489102633983829995466345041396458335624222517400764002950798859695268337665551412323,
  957539396919444376170249274045768229024019410992264380345812059915451654849429319832217714566110571552639271368646459906985183815723676552689539787866048660320106048364681501483091176913585724949605094160731525153825885051215551307977380071093821666346473180973023933679323723049151340518156598896567909680723927178944739259137030632228480933780882868551332853420250403358108316191430966760396362531098975948231819,
  422596128238731879763879865259778422930155600000711071768261492310088218999469923330232175388898895751065034890402996924950975743727816628668439567282124133723881216704589490865304336903098009931488001186182259994343663016691336825171637085075929256127459092201481889397297169269751227006212858446105714483091646553547675821341948490627533329577484689814927463368886539143523771166334559183484982505068250938922933,
  892921437047212545329723406511836972483315324609441183185615069445496436643642952809674572937048791095315172926811305295846257326945346747173528255694935020312210429224499184824646048247271654262605397729935005757402062657345238643495321577789186116934658298725315639610824874059019612994106827604850516622668672667317890901498040243282474231471154111423190051854697240113480230539691229560328059888773846969699486,
  955613083749484666441784824142545574575277452725083186785772257393047561561937548130956221437000784066697518158632780483658461240231704321777760428848690920168563431359154646659670349524851475463804430061824778481275032443478610378559200721960470139537934753161622157648236268731760062449311662292862817814102152837456261946992266390293]

private def model_packet0 : ClippedChartReplay 64 93 8 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP509D160N64 (by decide) (509/349:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(236658973/312500000000:ℚ),(236634613/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999667352899/1000000000000:ℚ),(3799788957/625000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3414576447/125000000000:ℚ),(-25603516713/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 93 8 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3397054439686366890434439877657222247571098489146809012459925694550893557393616575496175020304850263885114432621629684659393474730209364096667016541414239560479144623526172249180114828313058184653657651463043026890835609904954503908401885044551809 (-308079368400817116676383/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400872763544857670824031048860562955573634536644783860996857886239846000734988180767836813643861919965248808044139408981859267294769088083943757967635369957287039431355203055521157381778403574428573661450109026618306486696255566838321740549542146 (-38553206776944267060681/9842500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400307597227808438158021153285677716297553128698825877464807674284349755622941798888964212790300115109818570532400061141012590389974187063827197696644816339334129564633929188576272242573861287988849962564228165023828150624841228349859325167693952 (-154187199319334017864593/39370000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400693013671414738389729550073859615597239585940520881026241745543798095815106624527361269400920940004427379224789317367065145764937799602362030666642333644674433337379555087583824149168091746374342212314779696930791988421781741553779791729611012 (-154204673194595865468879/39370000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400603776884512924740843607514017090372092255434554690940082006669352044044470212337258851669648439608860034456084416038271120974844618937175973523292716262685840482585623973169971309583530320661128073322602688827198308471709759796101193298170113 (-771003138716309793624147/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400161526036637758079121759429149411654664199868372387548476842216897770069502471793607842759670750991117949697152538631344068432735924502106114736139402705895296737803116702697866320830446739911294307242990904198248751988637840215474836188610688 (-770902869133923364539129/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400563742750983814447977761868713807181766523619769092491013798614850236749871059280158173680701746960304320618046318001144545255103484426785179163868480185949355890112169574686853820545234014021600327791294060883638753388647309557060038533140740 (-7709940754587054465387/1968500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3383115815063167184526989299039935968217453366559966275915618232410649627638843545176560156026824823837273394184144143800554597945370456133085791135200917021029289848424154108451302974193486972659999425744566433054327586619447173530135179188326660 (-767038173029536089152637/196850000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399105375063105090761560360602150068883908386907329243344349525368213659982778170644297435815613586799143572230937134762062526224126551065842696810646402443228467421550873753999301627792779876203183727179210193742823659073785575715178524582260866 (-154132686916701417132597/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398701309016631710941728668211022861923901122316675107759369864234820948499130931156205891743728356219200189950573701838165728279224639233189802437120483466270314136566371672537909519053543958805963027427740187303785512598908122336842917075202178 (-77057179685671374983673/19685000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400874222173014779464757274571796195187596983383007619847344690361492631965666918805105703303507679472717317150847683618724949796501394087352601030868862820550893930453913473193768067666467505056338652597804838331007521162970584737561631762321538 (-96383057699719378159047/24606250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3383986563979148191443094343867039850647844576689193071668501000650257741023468707859919933493904161385310772991976544261168928240009632138195341540075580717026410542489457926495509865113368984355053172414748388866746145366513828527463126872445190 (-383617806991813555714803/98425000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3399726620423412682465865224484497211793359164004937927092082461807897460557944721917945524690535422100542707330956916803069790943448572160221605087674903884933211331583143433967164431793829472602460224005211526101506211238521808961725504114217223 (-385402142795269090698213/98425000000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤93) (j : Fin n) :
    Fin 93 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
  decide +kernel

private theorem supportThrough93 : ∀ j : Fin 29,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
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
  by_cases h93 : j.val<93
  · let offset : Fin 29 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough93 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 93 8 4 :=
  .split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3397054439686366890434439877657222247571098489146809012459925694550893557393616575496175020304850263885114432621629684659393474730209364096667016541414239560479144623526172249180114828313058184653657651463043026890835609904954503908401885044551809 (-308079368400817116676383/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400872763544857670824031048860562955573634536644783860996857886239846000734988180767836813643861919965248808044139408981859267294769088083943757967635369957287039431355203055521157381778403574428573661450109026618306486696255566838321740549542146 (-38553206776944267060681/9842500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400307597227808438158021153285677716297553128698825877464807674284349755622941798888964212790300115109818570532400061141012590389974187063827197696644816339334129564633929188576272242573861287988849962564228165023828150624841228349859325167693952 (-154187199319334017864593/39370000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400693013671414738389729550073859615597239585940520881026241745543798095815106624527361269400920940004427379224789317367065145764937799602362030666642333644674433337379555087583824149168091746374342212314779696930791988421781741553779791729611012 (-154204673194595865468879/39370000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 93 8 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400603776884512924740843607514017090372092255434554690940082006669352044044470212337258851669648439608860034456084416038271120974844618937175973523292716262685840482585623973169971309583530320661128073322602688827198308471709759796101193298170113 (-771003138716309793624147/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400161526036637758079121759429149411654664199868372387548476842216897770069502471793607842759670750991117949697152538631344068432735924502106114736139402705895296737803116702697866320830446739911294307242990904198248751988637840215474836188610688 (-770902869133923364539129/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400563742750983814447977761868713807181766523619769092491013798614850236749871059280158173680701746960304320618046318001144545255103484426785179163868480185949355890112169574686853820545234014021600327791294060883638753388647309557060038533140740 (-7709940754587054465387/1968500000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 93 8 4 :=
  .split 1 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 93 8 4 :=
  .leaf (decodeClippedLeaf 16 3383115815063167184526989299039935968217453366559966275915618232410649627638843545176560156026824823837273394184144143800554597945370456133085791135200917021029289848424154108451302974193486972659999425744566433054327586619447173530135179188326660 (-767038173029536089152637/196850000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 93 8 4 :=
  .split 2 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 93 8 4 :=
  .split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399105375063105090761560360602150068883908386907329243344349525368213659982778170644297435815613586799143572230937134762062526224126551065842696810646402443228467421550873753999301627792779876203183727179210193742823659073785575715178524582260866 (-154132686916701417132597/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398701309016631710941728668211022861923901122316675107759369864234820948499130931156205891743728356219200189950573701838165728279224639233189802437120483466270314136566371672537909519053543958805963027427740187303785512598908122336842917075202178 (-77057179685671374983673/19685000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400874222173014779464757274571796195187596983383007619847344690361492631965666918805105703303507679472717317150847683618724949796501394087352601030868862820550893930453913473193768067666467505056338652597804838331007521162970584737561631762321538 (-96383057699719378159047/24606250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3383986563979148191443094343867039850647844576689193071668501000650257741023468707859919933493904161385310772991976544261168928240009632138195341540075580717026410542489457926495509865113368984355053172414748388866746145366513828527463126872445190 (-383617806991813555714803/98425000000000000000000:ℚ) true))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 93 8 4 :=
  .split 0 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 93 8 4 :=
  .leaf (decodeClippedLeaf 16 3399726620423412682465865224484497211793359164004937927092082461807897460557944721917945524690535422100542707330956916803069790943448572160221605087674903884933211331583143433967164431793829472602460224005211526101506211238521808961725504114217223 (-385402142795269090698213/98425000000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 93 8 4 :=
  .split 1 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree8_packet0 from rfl]
  exact packedTree8OK_packet0

private theorem numeric310Signed323BoxG2S12Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (127/40:ℚ) (509/160:ℚ) (509/349:ℚ) supportGrid310SharedP509D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP509D160N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG2S12Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG2S12Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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

private def gridExponents310SharedP51D16N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114042283633, 10114042283636), (10228489423879, 10228489423882), (10343339727117, 10343339727120),
  (10458591519709, 10458591519712), (10574243147615, 10574243147618), (10690292976015, 10690292976018), (10806739388944, 10806739388947),
  (10923580788939, 10923580788942), (11040815596690, 11040815596693), (11158442250702, 11158442250705), (11276459206968, 11276459206971),
  (11394864938647, 11394864938650), (11513657935753, 11513657935756), (11632836704849, 11632836704852), (11752399768753, 11752399768756),
  (11872345666245, 11872345666248), (11992672951786, 11992672951789), (12113380195244, 12113380195247), (12234465981622, 12234465981625),
  (12355928910800, 12355928910803), (12477767597277, 12477767597280), (12599980669918, 12599980669921), (12722566771715, 12722566771718),
  (12845524559547, 12845524559550), (12968852703946, 12968852703949), (13092549888872, 13092549888875), (13216614811487, 13216614811490),
  (13341046181945, 13341046181948), (13465842723172, 13465842723175), (13591003170664, 13591003170667), (13716526272284, 13716526272287),
  (13842410788060, 13842410788063), (13968655489996, 13968655489999), (14095259161883, 14095259161886), (14222220599106, 14222220599109),
  (14349538608475, 14349538608478), (14477212008035, 14477212008038), (14605239626902, 14605239626905), (14733620305090, 14733620305093),
  (14862352893343, 14862352893346), (14991436252975, 14991436252978), (15120869255708, 15120869255711), (15250650783520, 15250650783523),
  (15380779728490, 15380779728493), (15511254992647, 15511254992650), (15642075487826, 15642075487829), (15773240135523, 15773240135526),
  (15904747866757, 15904747866760), (16036597621927, 16036597621930), (16168788350684, 16168788350687), (16301319011792, 16301319011795),
  (16434188573003, 16434188573006), (16567396010927, 16567396010930), (16700940310911, 16700940310914), (16834820466911, 16834820466914),
  (16969035481378, 16969035481381), (17103584365139, 17103584365142), (17238466137277, 17238466137280), (17373679825025, 17373679825028),
  (17509224463652, 17509224463655), (17645099096351, 17645099096354), (17781302774138, 17781302774141), (17917834555744, 17917834555747),
  (18054693507512, 18054693507515), (18191878703296, 18191878703299), (18329389224364, 18329389224367), (18467224159298, 18467224159301),
  (18605382603902, 18605382603905), (18743863661103, 18743863661106), (18882666440863, 18882666440866), (19021790060090, 19021790060093),
  (19161233642542, 19161233642545), (19300996318748, 19300996318751), (19441077225917, 19441077225920), (19581475507856, 19581475507859),
  (19722190314887, 19722190314890), (19863220803766, 19863220803769), (20004566137600, 20004566137603), (20146225485773, 20146225485776),
  (20288198023867, 20288198023870), (20430482933585, 20430482933588), (20573079402679, 20573079402682), (20715986624873, 20715986624876),
  (20859203799794, 20859203799797), (21002730132902, 21002730132905), (21146564835414, 21146564835417), (21290707124245, 21290707124248),
  (21435156221932, 21435156221935), (21579911356573, 21579911356576), (21724971761759, 21724971761762), (21870336676511, 21870336676514),
  (22016005345219, 22016005345222), (22161977017574, 22161977017577), (22308250948514, 22308250948517), (22454826398157, 22454826398160),
  (22601702631748, 22601702631751), (22748878919597, 22748878919600), (22896354537023, 22896354537026), (23044128764297, 23044128764300),
  (23192200886587, 23192200886590), (23340570193903, 23340570193906), (23489235981043, 23489235981046), (23638197547541, 23638197547544),
  (23787454197615, 23787454197618), (23937005240111, 23937005240114), (24086849988461, 24086849988464), (24236987760624, 24236987760627),
  (24387417879045, 24387417879048), (24538139670600, 24538139670603), (24689152466552, 24689152466555), (24840455602504, 24840455602507),
  (24992048418352, 24992048418355), (25143930258240, 25143930258243), (25296100470513, 25296100470516), (25448558407677, 25448558407680),
  (25601303426351, 25601303426354), (25754334887226, 25754334887229), (25907652155025, 25907652155028), (26061254598457, 26061254598460),
  (26215141590178, 26215141590181), (26369312506752, 26369312506755), (26523766728608, 26523766728611), (26678503640003, 26678503640006),
  (26833522628982, 26833522628985), (26988823087341, 26988823087344), (27144404410585, 27144404410588), (27300265997900, 27300265997903),
  (27456407252105, 27456407252108)
]

private def supportGrid310SharedP51D16N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP51D16N128[i.val]!⟩

private theorem supportGridValid310SharedP51D16N128 : supportGrid310SharedP51D16N128.Valid (51/35:ℚ) (51/35:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[955818407128417236042816527328842059770209676739651396058276662908837657698021519739065069383904482812200980203203363775562772068736024535509669747687732775033633999657721240063432782606119396567664417905648851122613446398465272148557813339172208041390569905480181300344508192235151155154174549833278979635485616407266988999378116444812961097193440589464642755100771803240416821945256980584080805916151919979596892,
  946295640546184679656682575548087602479242887365349695963396025893051207136187849730911972556428173027563340610770435536561407472250310854364293588719714813439456941246333133606171483348521935850875188472884500280411351988251255315742307289316631293574421958804348168701156147162849406258947289146863085050758081653413399066840706674373682359906671185861887333400601856671189569682348588776792772474065019839004555,
  946975766995674837520323839225913189181684719748311945028804879029996104549935547030261288900899729914036784031277697613599129245295635990347376723055482729294906889132917444073466822654336324595825229153191899418440923922243874973046292751428978576912142721305978577241929065341316375580262172674621433495926207108654756189877263425827633119003780498350555939353259203007554718505459356428643105301434491877325025,
  875688236776585242143230022286381080988975912593202113346549703826308448595996310344166087193669486975154392978987428969079468023623553119135908623066116184919580098084465058738816865965432495889448952183912842211260275836549035684270921776905656286338466244212271211802833480547795468654635491812650983283855326818985881083325493524663739256115531192257057745004753211250343912632691349920557725651516839079660476,
  964125688704153801742342645570891443061692178846632039060666770792366872166281411639286691831713118533064856549863094232907473238070118282615593621849113879982317867414900737468579448297771419971848898632192191546982430658429493991707836256558847866468663587230430096658442732744921074258329002195195158931967358243694590772088659454369589040572028671154850091260147721830151216328906876603226604630627338205459550,
  944536432539067855397846364237849471664316658129610385168267675335685941260205715267226665107561379816798520658759849630906029673285470116209778818869554591652153663423815481206839624690907273252835995348178203910643354833096341830871749138524499098054723691370800832843521352298364904313135731202382184827127969375960623668271395857936836803468329731330991719225473069626275686370067106899960239295778321566858552,
  162129369713073608079256277810679460475575078728903820390510036884545879920958445174993838715504202134542321780993850112070718577653606690266160812930963528467905812762310632183665575067677237126051193439834213054852831639064645474091459722227912975043088021682109479492249127200420536]

private def model_packet1 : ClippedChartReplay 128 107 13 4 where
  core := ⟨⟨(1822282051/1577900000:ℚ),(18421894251/7889500000:ℚ),(877/1250:ℚ),(486888536529/2000000000000:ℚ),(845127746339/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP51D16N128 (by decide) (51/35:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(232136547/312500000000:ℚ),(464226083/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2104833777/625000000000:ℚ),(4205807263/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999343775727/2000000000000:ℚ),(187269723/31250000000:ℚ),(4205807263/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999343775727/2000000000000:ℚ),(187269723/31250000000:ℚ),(464226083/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2104833777/625000000000:ℚ),(231923549/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996720761769/5000000000000:ℚ),(149800619/25000000000:ℚ),(748392033/125000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996720761769/5000000000000:ℚ),(7022749557/625000000000:ℚ),(464226083/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996720761769/5000000000000:ℚ),(149800619/25000000000:ℚ),(748392033/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970374309521/10000000000000:ℚ),(16917679017/625000000000:ℚ),(4205807263/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(33804517391/1250000000000:ℚ),(-12694521287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9511256397/625000000000:ℚ),(208748331/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9941052847219/10000000000000:ℚ),(33804517391/1250000000000:ℚ),(32771592/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9511256397/625000000000:ℚ),(9433269207/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 107 13 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3409955745267420564486229617718099924895607301905683981936031044002695380801650849900666991599552617878494433041595784455571408400480137907304682513561093468195218833959537166639479095386419417236633290602675674076256249457820997200995398375608449 (-30985815268644543205258167/7889500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410503355952721129239938995871973347822601650259254609625492965739063800328375810794386997427443315979084075978602830087361495475614212730571394617822627185362101098331254149895531849389101566446060061516247689580872335784572241932926396896882946 (-30990791364452047437773529/7889500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3410878483858432909391260093717432658883809124127936762526439236894590827236905059482481094311295934695184471509351871424133991134770019709731405123143370861928851680031868927970266924311740834719955665009750776060785819485110995009744447109755011 (-6198840098663875658664711/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411458028081603483474714469167317939088543151563126680829363897030349675463034437173878622052837275445326090574344003995752659580165626113577653644883299680115834427281007506628402494297728163345701585849739890888732215972122418805453589106110725 (-3099946669557740866740219/788950000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3403447945509449506514911351900345585491409343331610990008898106312974308550843651234485320643248377587363111025134610198712484671078803296359382211283132097343425888861633603752100452241378096062349154247344483099280289489879270782902434521133318 (-30926680317805236480804387/7889500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3411131555843705732562947381752574222388440726083791132981474555959500129410134039158340102892894231791323826231364609188626324446491501663852402962950436346070912606286609266499520928645179872287720784547158935238231908048055156821973267547598976 (-6199300018895613945230979/1577900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411350454255010744440532480519512548790415741703906132437405420358486550933962522896463052719002917481434762108420356852548629914543405710046659070358555594706814018617099842358233514922362381979524717767209116832086727783379776049883959370428681 (-30998489597126484600321639/7889500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3411493347720552701356074409040423941916588483132488804688470931754970595758198002472469210319318975345627538250077792998645635859346209864253215591137225140303187453933859964743238576435117636399680901762106286883339219984759327819558642354729217 (-15499893698952400818981981/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410963683370971733070574727520069911610767630332427322675349010835246691322349861568634714031295236217209215239111705957255010846716491107235830246673042794539354825068453722539751555527452455682418000644290243086478759922842054205277674545705088 (-30994974626210743939766079/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411341624345272880934524218201797833997030114252603622755597133626772330037194311976781333060584199063639111060737255234479461570206164073507411358112410461530867155292858427833769992145547335249761022283386197204819705594854154422896883361100041 (-3874801106330249980956747/986187500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3395969116149690321318255365347687892624517285428282662306412014175551882439723258944990925581312808190453467121823043251035078598472985388760244278692329069142563617027225807512721362639358735394914164234764788603978243275047311195417366587748617 (-7714680351418057929853821/1972375000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3409874583029245699941634759376330578280499398485423021707745686694547120994912508627004317110432611596350941180691812615017804183758360426893649584383675720750917620201032863614286523839781188227260601472713686936370177907099456502929774788186242 (-30985078523979091055526153/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409518886134341271062062626841217182620293715644924567978639865051472393682348267415851745564633454075989008397769168013163032576817970123779080635800302371766583021067645269963619307230900796578198564723032941133505546683120358142781518717472898 (-30981845995236746421780207/7889500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3409743358588960798848543728699273392601776304614846724189644490923047103423964671378018592509164767757463855759977513956629411553230479899976267874950352097394173054399082035318801877471659093903368533348457621182576347127670942472334971606134914 (-30983885803479574242893193/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409452179943081326021219280575181899045218367700683630836228533536994694882763665670688910671187374868154299962118481775517427210578562164197364019341286147068852577701357456431941471785847015322076760144410564707410283896000759415914789555392642 (-30981239325235336725010233/7889500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3393762915015005229253025070596199217710519623881046928356236943408613662657282701436184159620933324438061852023664642435988207481566509331022033707294753455842857749776757955511255888586250823565885340805696054928614064688529312532445415963078923 (-30838673369118262939872507/7889500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3409875103967873383289793884680080978831522516848728322229050903236747162997847627901656125094051584964344834476324485734620118342357293126049605329239976464508702986806779000024797036106062478603838920155410753217746559367009787954342406679408908 (-30985083022805776339859913/7889500000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (509/160:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤107) (j : Fin n) :
    Fin 107 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough107 : ∀ j : Fin 43,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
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
  by_cases h107 : j.val<107
  · let offset : Fin 43 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough107 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 107 13 4 :=
  .leaf (decodeClippedLeaf 16 3409955745267420564486229617718099924895607301905683981936031044002695380801650849900666991599552617878494433041595784455571408400480137907304682513561093468195218833959537166639479095386419417236633290602675674076256249457820997200995398375608449 (-30985815268644543205258167/7889500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 107 13 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3410503355952721129239938995871973347822601650259254609625492965739063800328375810794386997427443315979084075978602830087361495475614212730571394617822627185362101098331254149895531849389101566446060061516247689580872335784572241932926396896882946 (-30990791364452047437773529/7889500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3410878483858432909391260093717432658883809124127936762526439236894590827236905059482481094311295934695184471509351871424133991134770019709731405123143370861928851680031868927970266924311740834719955665009750776060785819485110995009744447109755011 (-6198840098663875658664711/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411458028081603483474714469167317939088543151563126680829363897030349675463034437173878622052837275445326090574344003995752659580165626113577653644883299680115834427281007506628402494297728163345701585849739890888732215972122418805453589106110725 (-3099946669557740866740219/788950000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3403447945509449506514911351900345585491409343331610990008898106312974308550843651234485320643248377587363111025134610198712484671078803296359382211283132097343425888861633603752100452241378096062349154247344483099280289489879270782902434521133318 (-30926680317805236480804387/7889500000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 107 13 4 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 107 13 4 :=
  .leaf (decodeClippedLeaf 16 3411131555843705732562947381752574222388440726083791132981474555959500129410134039158340102892894231791323826231364609188626324446491501663852402962950436346070912606286609266499520928645179872287720784547158935238231908048055156821973267547598976 (-6199300018895613945230979/1577900000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 107 13 4 :=
  .split 0 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 107 13 4 :=
  .leaf (decodeClippedLeaf 16 3411350454255010744440532480519512548790415741703906132437405420358486550933962522896463052719002917481434762108420356852548629914543405710046659070358555594706814018617099842358233514922362381979524717767209116832086727783379776049883959370428681 (-30998489597126484600321639/7889500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 107 13 4 :=
  .split 2 false packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 107 13 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3411493347720552701356074409040423941916588483132488804688470931754970595758198002472469210319318975345627538250077792998645635859346209864253215591137225140303187453933859964743238576435117636399680901762106286883339219984759327819558642354729217 (-15499893698952400818981981/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410963683370971733070574727520069911610767630332427322675349010835246691322349861568634714031295236217209215239111705957255010846716491107235830246673042794539354825068453722539751555527452455682418000644290243086478759922842054205277674545705088 (-30994974626210743939766079/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411341624345272880934524218201797833997030114252603622755597133626772330037194311976781333060584199063639111060737255234479461570206164073507411358112410461530867155292858427833769992145547335249761022283386197204819705594854154422896883361100041 (-3874801106330249980956747/986187500000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 107 13 4 :=
  .split 1 false packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet0 : ClippedChartTree 107 13 4 :=
  .leaf (decodeClippedLeaf 16 3395969116149690321318255365347687892624517285428282662306412014175551882439723258944990925581312808190453467121823043251035078598472985388760244278692329069142563617027225807512721362639358735394914164234764788603978243275047311195417366587748617 (-7714680351418057929853821/1972375000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 107 13 4 :=
  .split 2 true packedTree8_packet1 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 107 13 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3409874583029245699941634759376330578280499398485423021707745686694547120994912508627004317110432611596350941180691812615017804183758360426893649584383675720750917620201032863614286523839781188227260601472713686936370177907099456502929774788186242 (-30985078523979091055526153/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409518886134341271062062626841217182620293715644924567978639865051472393682348267415851745564633454075989008397769168013163032576817970123779080635800302371766583021067645269963619307230900796578198564723032941133505546683120358142781518717472898 (-30981845995236746421780207/7889500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3409743358588960798848543728699273392601776304614846724189644490923047103423964671378018592509164767757463855759977513956629411553230479899976267874950352097394173054399082035318801877471659093903368533348457621182576347127670942472334971606134914 (-30983885803479574242893193/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409452179943081326021219280575181899045218367700683630836228533536994694882763665670688910671187374868154299962118481775517427210578562164197364019341286147068852577701357456431941471785847015322076760144410564707410283896000759415914789555392642 (-30981239325235336725010233/7889500000000000000000000:ℚ) true)))

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 107 13 4 :=
  .leaf (decodeClippedLeaf 16 3393762915015005229253025070596199217710519623881046928356236943408613662657282701436184159620933324438061852023664642435988207481566509331022033707294753455842857749776757955511255888586250823565885340805696054928614064688529312532445415963078923 (-30838673369118262939872507/7889500000000000000000000:ℚ) true)

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 107 13 4 :=
  .split 2 true packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 107 13 4 :=
  .split 0 true packedTree10_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 107 13 4 :=
  .leaf (decodeClippedLeaf 16 3409875103967873383289793884680080978831522516848728322229050903236747162997847627901656125094051584964344834476324485734620118342357293126049605329239976464508702986806779000024797036106062478603838920155410753217746559367009787954342406679408908 (-30985083022805776339859913/7889500000000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 107 13 4 :=
  .split 1 true packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree16_packet0 from rfl]
  exact packedTree16OK_packet0

private theorem numeric310Signed323BoxG2S13Grouped4Support16 (p : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(509/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (509/160:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG2S13Grouped4Support16 (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18421894251/7889500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((1822282051/1577900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(2486888536529/2000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)=(2486888536529/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(14124698175323/10000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)+(((845127746339/5000000000000:ℚ):ℚ):ℝ)=(14124698175323/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (509/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2486888536529/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(509/160:ℚ)) ⟨2486888536529, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14124698175323/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(509/160:ℚ)) ⟨14124698175323, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG2S13Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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

private def gridExponents310SharedP511D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228282885425, 10228282885428), (10458172378630, 10458172378633), (10689655186512, 10689655186515),
  (10922718323415, 10922718323418), (11157349099593, 11157349099596), (11393535110258, 11393535110261), (11631264225187, 11631264225190),
  (11870524578852, 11870524578855), (12111304561035, 12111304561038), (12353592807901, 12353592807904), (12597378193500, 12597378193503),
  (12842649821672, 12842649821675), (13089397018330, 13089397018333), (13337609324101, 13337609324104), (13587276487298, 13587276487301),
  (13838388457215, 13838388457218), (14090935377716, 14090935377719), (14344907581103, 14344907581106), (14600295582256, 14600295582259),
  (14857090073017, 14857090073020), (15115281916818, 15115281916821), (15374862143529, 15374862143532), (15635821944522, 15635821944525),
  (15898152667935, 15898152667938), (16161845814125, 16161845814128), (16426893031310, 16426893031313), (16693286111373, 16693286111376),
  (16961016985839, 16961016985842), (17230077722001, 17230077722004), (17500460519198, 17500460519201), (17772157705231, 17772157705234),
  (18045161732913, 18045161732916), (18319465176753, 18319465176756), (18595060729749, 18595060729752), (18871941200310, 18871941200313),
  (19150099509281, 19150099509284), (19429528687076, 19429528687079), (19710221870911, 19710221870914), (19992172302135, 19992172302138),
  (20275373323651, 20275373323654), (20559818377427, 20559818377430), (20845501002089, 20845501002092), (21132414830596, 21132414830599),
  (21420553587994, 21420553587997), (21709911089241, 21709911089244), (22000481237102, 22000481237105), (22292258020116, 22292258020119),
  (22585235510625, 22585235510628), (22879407862867, 22879407862870), (23174769311128, 23174769311131), (23471314167950, 23471314167953),
  (23769036822399, 23769036822402), (24067931738384, 24067931738387), (24367993453022, 24367993453025), (24669216575058, 24669216575061),
  (24971595783336, 24971595783339), (25275125825300, 25275125825303), (25579801515558, 25579801515561), (25885617734474, 25885617734477),
  (26192569426804, 26192569426807), (26500651600378, 26500651600381), (26809859324809, 26809859324812), (27120187730242, 27120187730245),
  (27431632006146, 27431632006149)
]

private def supportGrid310SharedP511D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP511D160N64[i.val]!⟩

private theorem supportGridValid310SharedP511D160N64 : supportGrid310SharedP511D160N64.Valid (511/351:ℚ) (511/351:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[405039299175973823190190529835109386793598407516419531170318035877061330345267242724219223045771084612285902053338438219802734643541798272434204061413213061108048320565154406206772396975458710028518288687217379805389852172560869079912927390055628725282859816780153914798335164330559839780947940995975600575610028737591983889755012208344843578182222104246720927630759168354093673904919420265648265162693298093914839,
  948736754465598829938367571747734626244339179296496898436102091832849252430120793404617012804033820286662410836104192325403104174395708056686069954123710470936783875033191900457717367955032169407285933606137307736150323107316964995924251236439882617634789858921045051330819650538892701799868387614746600862352131246709223507442357461064175351358462097817891979227044459771112335732445480745221545326553729275432376,
  944971306141839298564317493641994192046483224434459466602078314665243578544634321946602201866134036592740141969726169605060772486892571471331594951824870316401264664766026876817959463622666739431866336225218152509072650645757046288701558112628697985440838687622654053292331519915820955710362650437410434450207423445975710822648860061374157840394805775156224804058096943146630898426019316955293936565092261998002525,
  878825485694757508296425351521855608814662321001248041470170272792972921029267178060489685273147185628050487798657675524561306611291689375885290333463483594704767462146757252501124997901915569217041902956082443164077903339846573985614265692022207846874386211958577938200713893382953815924578972634750874118240354058106865211866982703791450361632261082816482454580415065126500575804699443746453066439379689117995464,
  943868204640689996198133935829954310441113870609271259771611237502041277309146729886368044439467975368430105221880991136262469162015873870091473925047040465845868609493363914307784355558363005486265034314957215166270567481028059495235343414784237480016534173190456318790308382383608906146454002302397848128090382017620510100141749269793898444724082872961984371147064235764372237785695837650770139137881857956029888,
  943146548414367009568275692517991422864699295749898221813133750373812256533359221841497641444687518990086406666122904848130134451766813426887105373687878927447055615022361420104453393828616184891597824619403328464287206222336328420686030070423802705814268956160223622737848380275860380575323049376821068889635500761915496345565271282611350508381908688122296570832090111165280847466753947920705277671230102791495475,
  424084515243608339886402427705856826872633366051218219408613043999578340253453359994028783789995737952986797661540226511603901486115171607239851002030944880330017127192905842607940591088202060151764338196667601687063042182453787220600865711312382499000571243773390814092245003820570936297261991542821918261455786712137248595677130846055288893280520897901756014984026599344935117882271176202967546592454165374493027,
  2180048169250665860978157279450097074756970343484535539135005830537424938624356735673313982341293855392472385783284978191359944577373585404174063616293427751001300195999106982115958439222711752515612186297638705541281341960326199576231834151392252901480690532]

private def model_packet2 : ClippedChartReplay 64 122 13 4 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP511D160N64 (by decide) (511/351:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(91080567/125000000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3462248207/312500000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996763619897/10000000000000:ℚ),(3691782939/625000000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996763619897/10000000000000:ℚ),(3691782939/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3691415461/625000000000:ℚ),(922109607/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(454989997/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3691415461/625000000000:ℚ),(922109607/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970650310221/10000000000000:ℚ),(16748437777/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16733354171/625000000000:ℚ),(-25176094143/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(4113261213/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(16733354171/625000000000:ℚ),(4153060699/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 122 13 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3418779221412660705311899149023478594865043181059350468130746747748801300289474712205223726027018853453061680509057393346405919500026308659405582509326331772487638896610469985933235562107346414094939933285152516749370472923021014644945859868729473 (-1037567532411594186909753/263500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420623370201185099917059298783045734948082123102937409093327326007782631346254732631903191594098499388578239364937434902670061634767406465873106374823518752443073656993348253546890337332367907459710658793905990132106801800647797333684569166844162 (-1038127206475237814018487/263500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3421504225326541308951624391725778141842736337330608771545385912806407138420220537662851397315395266478011854122632665786823957089883086240260888431250704239733160279481538866483323326266771918002168165921469053487788459223476798395929734225424515 (-1038394590856079877923409/263500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3422053242546135481730969725892145253341481764522019740253075244084832137599215582623341815662365722168711006106480653445354780726491107613849711579898722740872794971669999540848052127351192637658588883619902117415018268890100056691162851784265989 (-1038561161830256187923541/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421477996066643234480016276639352918287409177350218603667387030995289203691738581229635684349856767563461179860463765726288749084002001334007851339585296691949639547333968760719603102868595071421151815696376382441263887162146893004694626818068741 (-1038386588615520355740549/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3414004558421678829220821727431513345131165832150829645087227803633525525013449212449839352368460527350566666034795757256251622586703206675686729426096003619219940116651112903615907427844808776680888307140768483442605112585213391949234431985455365 (-259029615797819112739851/65875000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3421810615380345289818359558677828670447834063505330498932748926824360171900647680843356715774591064258872132181943394639813046751622611896681481639122331411901812972092916108972750497727065871170450200272045204176687801891473936481932625378095232 (-1038487551417274230251763/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422041886084055078936062693314237515192523367180710476237114795829329746322172479971589792351078026484655459787806649084589372645175945896740207902622143184755648669895177992401698052072641808610595618932925097221789222721465165778630142243639561 (-519278863897095052408107/131750000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3422107315975677252845030617444260158176255676189229194277422909941508063535767531280406331018806367897461998491130614002546858511550230671979656521896188083449341129080522732719692827280491108178634622169414466789224506531743311851379011892285697 (-64911098118017462082663/16468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421742242185477058447429817893741074627745220781810171420588632042465657047926729321294243706254003783673355477768732689263920641208140945071342365232397955234976093626929239890737563824080343729966273592400392697121476030220342630000826512334976 (-259616698387836738712899/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421877087149223632294815749703652610905242665618414522676491908810881024148026262530160622045177538436730012803739053732732885806969078019756058795500642858240376884349100078695648846621924549614931784474883405130389774508126650437778644476367113 (-32453366099144925247731/8234375000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3404955255381388374465690003304165808626246436752904344624031358853050658389766059593129325794897607669937976093289459057702632671234487937167184899867512577247152017071147875992254137028468523195230414980375230337070547884717027600471337395294473 (-129171510290781597336057/32937500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420653845110897587880866633735950762511669950519834420181968614042553608021586605973182728298953529879135638394208036652150959112422513357796087034838029517176403786395431766696926542843471780589480905183393924705332244271963973420514464116949122 (-20762729274736364356671/5270000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420365427439744297010826936428819535690377227404915384982921593747640521107132224822578179443056568911610886465727578777440892508916074824656359058633013981156148191392790901404581269989689449012023114516107549283778718488962641861722500628578434 (-1038048950970864300562911/263500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420495818378224523336351531056973062900779292734889598549335521580686849984047635972324761536107455580644724143575667865763269200548766772849947654089996820813436561106633716251458438428845622871237745815217051642990243720593026694951404925214850 (-103808851783457833987509/26350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420226284732320802748135134020051886550487936919203129837696089285248267781897185308065123546342877827572098984425531985687364358382690616897755547261903571508505540597722512161796981239825692605254712351251127512202398526350063498460355192762498 (-519003355120021130618373/131750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3404922879045685337558189192738442226976008209713058029687532715589696442035174402803995109419783455270038600758202976429811099129005120445767374322430436323485471966706887818555265805434979815407583786030514808621243626107738688513534406173659403 (-516681139484329509270051/131750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3421762142041050193692512691973119620601155260036288501918980683459751511628014074300621257213357319730825859402640228939091923118059396079060232270805669346055230913455032094550167883129433156909103569455022626222328203259459420739615383047901452 (-1038472829907828876138801/263500000000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (51/16:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤122) (j : Fin n) :
    Fin 122 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough122 : ∀ j : Fin 58,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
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
  by_cases h122 : j.val<122
  · let offset : Fin 58 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough122 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 122 13 4 :=
  .leaf (decodeClippedLeaf 16 3418779221412660705311899149023478594865043181059350468130746747748801300289474712205223726027018853453061680509057393346405919500026308659405582509326331772487638896610469985933235562107346414094939933285152516749370472923021014644945859868729473 (-1037567532411594186909753/263500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 122 13 4 :=
  .leaf (decodeClippedLeaf 16 3420623370201185099917059298783045734948082123102937409093327326007782631346254732631903191594098499388578239364937434902670061634767406465873106374823518752443073656993348253546890337332367907459710658793905990132106801800647797333684569166844162 (-1038127206475237814018487/263500000000000000000000:ℚ) true)

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 122 13 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3421504225326541308951624391725778141842736337330608771545385912806407138420220537662851397315395266478011854122632665786823957089883086240260888431250704239733160279481538866483323326266771918002168165921469053487788459223476798395929734225424515 (-1038394590856079877923409/263500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3422053242546135481730969725892145253341481764522019740253075244084832137599215582623341815662365722168711006106480653445354780726491107613849711579898722740872794971669999540848052127351192637658588883619902117415018268890100056691162851784265989 (-1038561161830256187923541/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421477996066643234480016276639352918287409177350218603667387030995289203691738581229635684349856767563461179860463765726288749084002001334007851339585296691949639547333968760719603102868595071421151815696376382441263887162146893004694626818068741 (-1038386588615520355740549/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3414004558421678829220821727431513345131165832150829645087227803633525525013449212449839352368460527350566666034795757256251622586703206675686729426096003619219940116651112903615907427844808776680888307140768483442605112585213391949234431985455365 (-259029615797819112739851/65875000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree3_packet2 : ClippedChartTree 122 13 4 :=
  .split 1 false packedTree1_packet2 packedTree2_packet2

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet2,packedTree2OK_packet2⟩

private def packedTree4_packet2 : ClippedChartTree 122 13 4 :=
  .split 0 false packedTree0_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 122 13 4 :=
  .leaf (decodeClippedLeaf 16 3421810615380345289818359558677828670447834063505330498932748926824360171900647680843356715774591064258872132181943394639813046751622611896681481639122331411901812972092916108972750497727065871170450200272045204176687801891473936481932625378095232 (-1038487551417274230251763/263500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 122 13 4 :=
  .split 0 false packedTree4_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 122 13 4 :=
  .leaf (decodeClippedLeaf 16 3422041886084055078936062693314237515192523367180710476237114795829329746322172479971589792351078026484655459787806649084589372645175945896740207902622143184755648669895177992401698052072641808610595618932925097221789222721465165778630142243639561 (-519278863897095052408107/131750000000000000000000:ℚ) true)

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 122 13 4 :=
  .split 2 false packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet1 : ClippedChartTree 122 13 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3422107315975677252845030617444260158176255676189229194277422909941508063535767531280406331018806367897461998491130614002546858511550230671979656521896188083449341129080522732719692827280491108178634622169414466789224506531743311851379011892285697 (-64911098118017462082663/16468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421742242185477058447429817893741074627745220781810171420588632042465657047926729321294243706254003783673355477768732689263920641208140945071342365232397955234976093626929239890737563824080343729966273592400392697121476030220342630000826512334976 (-259616698387836738712899/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421877087149223632294815749703652610905242665618414522676491908810881024148026262530160622045177538436730012803739053732732885806969078019756058795500642858240376884349100078695648846621924549614931784474883405130389774508126650437778644476367113 (-32453366099144925247731/8234375000000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 122 13 4 :=
  .split 1 false packedTree8_packet2 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet2,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 122 13 4 :=
  .leaf (decodeClippedLeaf 16 3404955255381388374465690003304165808626246436752904344624031358853050658389766059593129325794897607669937976093289459057702632671234487937167184899867512577247152017071147875992254137028468523195230414980375230337070547884717027600471337395294473 (-129171510290781597336057/32937500000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 122 13 4 :=
  .split 2 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 122 13 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420653845110897587880866633735950762511669950519834420181968614042553608021586605973182728298953529879135638394208036652150959112422513357796087034838029517176403786395431766696926542843471780589480905183393924705332244271963973420514464116949122 (-20762729274736364356671/5270000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420365427439744297010826936428819535690377227404915384982921593747640521107132224822578179443056568911610886465727578777440892508916074824656359058633013981156148191392790901404581269989689449012023114516107549283778718488962641861722500628578434 (-1038048950970864300562911/263500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420495818378224523336351531056973062900779292734889598549335521580686849984047635972324761536107455580644724143575667865763269200548766772849947654089996820813436561106633716251458438428845622871237745815217051642990243720593026694951404925214850 (-103808851783457833987509/26350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420226284732320802748135134020051886550487936919203129837696089285248267781897185308065123546342877827572098984425531985687364358382690616897755547261903571508505540597722512161796981239825692605254712351251127512202398526350063498460355192762498 (-519003355120021130618373/131750000000000000000000:ℚ) true)))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 122 13 4 :=
  .leaf (decodeClippedLeaf 16 3404922879045685337558189192738442226976008209713058029687532715589696442035174402803995109419783455270038600758202976429811099129005120445767374322430436323485471966706887818555265805434979815407583786030514808621243626107738688513534406173659403 (-516681139484329509270051/131750000000000000000000:ℚ) true)

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 122 13 4 :=
  .split 2 true packedTree13_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 122 13 4 :=
  .split 0 true packedTree12_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet0 : ClippedChartTree 122 13 4 :=
  .leaf (decodeClippedLeaf 16 3421762142041050193692512691973119620601155260036288501918980683459751511628014074300621257213357319730825859402640228939091923118059396079060232270805669346055230913455032094550167883129433156909103569455022626222328203259459420739615383047901452 (-1038472829907828876138801/263500000000000000000000:ℚ) true)

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 122 13 4 :=
  .split 1 true packedTree16_packet1 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree17OK_packet0⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree18_packet0 from rfl]
  exact packedTree18OK_packet0

private theorem numeric310Signed323BoxG2S14Grouped4Support16 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (51/16:ℚ) (511/160:ℚ) (511/351:ℚ) supportGrid310SharedP511D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP511D160N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed323BoxG2S14Grouped4Support16 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG2S14Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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

private theorem supportGridValid310SharedP16D5N128 : supportGrid310SharedP16D5N128.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def supportWords_packet3 : Array ℕ := #[943503885916771887514496993515177043072230461860862886991511100458765264249640663516106230131143552595820307418812695033604693794497974447880246194495810566050805563825690062015537799679140020735505485559386550552997383237350529775311677185221103715799623791163214899578093688616711011419442699778296114095382137079971664899553826168785028593128442661189025317797631511029373118675381768978733541530801137746736424,
  950828298824414964762051544613603699424809462190954313939714795062622281441135690164137782497552660873409292192543152970579795270065358025474073389757527939181071968961636332080299748041218757725708099174818050003837678061600090073257578852730742608214205443648994695098228473913978165291029233779205229871856309501794927767145845863782802306189809080180392929410245045450627311551394116471996844243822160001262148,
  417140384400742145554067047279964029974574481390409907537672087807769560364130824927598380763107437943681812705038974959365024618134598741416768584028174442008798676479263831373287013885386939641112310637616680086176206703920811398421967175626972937903246163580074437594309769165276842409969440165906071012376386949717819602991987968488529008162777523971510515491652014105863555819061569825993788200025511162801988,
  954150573258848308380485088144387638272720348427864175050302641303831394105435500947342861602710341590137273468682724628767912779106094669595443895478708237747285532206271548603453759207179704488709638594379728094967992463327366488785331359390404561447411837050418684884318396706615028835161763609829912212597259320080003739821152016698210209875254842190851675088102496271538997256578936489076629577596446788077706,
  877352673154995656524459331251366656758419073883544547814556702042668156264421546833679414479466552441783441070939572680024196978429657244957150178584407241957843159652393610341852478277346727219629279272700788001998332376103959925538089173776989905523103021487312969369925211895827063626477740458663260886205612539920993066639670633017366044907527489058995438305789006704258449851822200009354850760210485235356421,
  964166366524250653775886702815946438761624358260073499715478128989318194041935172335541754780868590174243414561989505849367384823494993236773605667873561332690365506619509625918175086814407334496309473113852726542182581401727149810252130871329007460713629149829516059342036947021103778414005516176996681813325712131605633617440954220769337060570282050104708598063376968905372791000362424428132858533990890156817667,
  423401015945084563498657110133002663387394889327853834830088188856056102541526712634048089603932550909758298974043805587756592897827588657526635954201575712680346498569495961754285275959803288740726510207106828188802405751172568039766331010989327575897284186548007012788672670862941985475774303651832298418414477181647446163860352525750143235996511282169219615112741366409116795740249768796031843418285617753906923,
  891284352646745644871211221683356644768842509662652199626725545426542806371087422299642189320528615979799547855867287928441129794551852941915705495354101812723070108977365095719555565995547890469331318039300118164847142595624373450775541178201917294104784647947023947454691444680250497762797068276909127921272860054052653402048865891893852786052183279185994152879008467519410008751896545657008475606745126117528625,
  74842507361805235007918462438685360000364711620279651133295527144964052158739786208280253333300189449050487468798443848661554287799747332451106970783796531969045442191131488263152629119962338692967050638124921677603688429181106397381047819406566796767402065906037803904745957764187458717904477509196394924401999319698493953549253420566452537013978894570630360331]

private def model_packet3 : ClippedChartReplay 128 142 18 4 where
  core := ⟨⟨(1835873729/1584100000:ℚ),(18406577529/7920500000:ℚ),(877/1250:ℚ),(242384336479/1000000000000:ℚ),(1681776432213/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet3[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(446703761/625000000000:ℚ),(446659991/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2042823411/625000000000:ℚ),(4081989673/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999361909101/1000000000000:ℚ),(426725797/39062500000:ℚ),(446659991/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996807760701/10000000000000:ℚ),(3638943061/625000000000:ℚ),(446659991/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996807760701/10000000000000:ℚ),(3638943061/625000000000:ℚ),(4081989673/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(999361909101/1000000000000:ℚ),(454823343/78125000000:ℚ),(3635685999/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(446703761/625000000000:ℚ),(446659991/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1999231749727/2000000000000:ℚ),(18496991/4882812500:ℚ),(236700027/62500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999361694667/2000000000000:ℚ),(454823343/78125000000:ℚ),(223151837/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(124856747197/125000000000:ℚ),(3723465049/312500000000:ℚ),(236700027/62500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4995538573609/5000000000000:ℚ),(61369483/7812500000:ℚ),(3635685999/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2042823411/625000000000:ℚ),(223151837/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(999361909101/1000000000000:ℚ),(454823343/78125000000:ℚ),(3635685999/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(997092383597/1000000000000:ℚ),(33161810853/1250000000000:ℚ),(4081989673/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4141537811/156250000000:ℚ),(-24964665993/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1489898307/100000000000:ℚ),(1013120327/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(198842822783/200000000000:ℚ),(4141537811/156250000000:ℚ),(16447097429/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1489898307/100000000000:ℚ),(18473338083/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(5208747009/10000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(5208747009/10000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 142 18 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3429132459884686734702190979870212722579526749139879148484978764657739903937271554462378419074457480947698508533663927767530202253725237763107185355632829775295715758660907483539199802614825030367550954276633439735540532498171776058270465722409089 (-31282507562963275004605203/7920500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431649635333098970682567017625004051073128560208383696074289145444635380351091627154534859357950152247647956056840099312509098560432968733063123619865614243105434777735617765618897225619836617804581527940654021061819715496668878098041617292374274 (-7826367798989350227903807/1980125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3432194380855947767874438192501799418907538842420067572418128951319205100083310308176903551731596450376392292776669937275451809552297483874362211152748960462071385639107489247448196785076091687120765753879981881276534180465662450557967081587634307 (-6262088134380021056214543/1584100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3432024216253252718811001538051832202647859393764183061038365210382090725221658365574431866044518070864105120916591627821920815561434398120835306454359147560279005090260402242122640422961533957063980174569435349609037693723202657699686633728815365 (-122300342853727198191573/30939453125000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3431976133617927604588242646862376067905180126387797959488705322434937906243130366995638747669873110581924886877334600969453059642643656324761924490972303627582753868056422100769569810995437251998949374271045609004823564978846987659475720175898753 (-78271123406092465238703/19801250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432617304880739258634851369810022418164442619253996489698332121239856593951946780050185612908423220945485946599489903856367569586272852374980969716676405972795334530826386472255432892156012946004741458798573497859648655685015833717419398187720969 (-7828574851947880886954757/1980125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3432350532209561837669033396841297909372631499297338119982371335371268767209770739428171555538086121422067719715751224901376042860946694575692295471097234939278319516616735861043367557766338134345826504980328642190665377206353870954651066243920133 (-6262372973023359892030227/1584100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3423949302868897295222168505167847999632919008891734690413242077162544774480188921161398380650853316105724878445859480532156482236671341150424633521883596160879351732754547967671382531109038869873941363064279407672117043076526504466442689114714373 (-31235224425470575458249663/7920500000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3432572660440356650866709749936075565270705277212096497252829793363196018426742494341954563201297157660212172949753702503771069509255543966462822085587889941958040179703497167252396095146178002876133823260987447590142620663625026366178422621626496 (-7828472813986739319070557/1980125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3432470738797873213528956705941804282984219538699257130245499100946010395407564065759166223593554570144017430936552456651569534856403687339830769918055196077968459287790538823341414576319686738108002995067204722120343371416327031158901249904128257 (-3914120183976482656017693/990062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431629969899908143889194975263545843052082852202018043570471836526998960573423129855147295225768540199116232585536174552707384609100505779755648592342184349925448394628751594390095917355144295803377267750025649872781299471583313948457015707738240 (-31305291220274262368819829/7920500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3429207579234782247080544024978688121087899613064633550654596638750738140463763101782749175296714233504845223652621484900976142189802428368281471791285835991094785559967973399441255807028121070296612133905914049797076855478194706762246078625366145 (-31283193068228066836775763/7920500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3431956025386903313447152638833084100645154678558202760298927421791614032278843017362688919554871686915707262875557439616586279237022448841173808184671020449148103566139260915848052526359019170823738396127151056795212882392660392514380158318559363 (-31308266359979998937305329/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432639158256165715773333360048478158530853429999376805630064373573166213604834203908214241234790401005918889237199409412016844633994016514086945226724412578069980994790439446592949161652514940631091231637176446150480887769435280995932039018623237 (-31314497692688292391508547/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3423204282490679963176335938893198909322039368213545624953072993253545949228349596356864034983173124060438649442297136210561429891460241326757144255788140885155052248332573002328482707548886693392704276642426166693727787291315185107388307024818434 (-312284276847858271263831/79205000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3432564455656972446029818581977738614299175849384799167807140546405455831963988504310851486736943638224111571646254291187074533409892666467868129340976119974511612911621599232047922131588856952174269196359695033170488335266882206014631598650228864 (-6262763215591362808549047/1584100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3432615090891572196262505813893279054797884224167227457585155748517619403039785298172364144298384464162591272623711067047089959483157986743662971202022397680105873594077630606342681423223378791209012535417296580233440887683720755374203498158797070 (-31314278548060974547262907/7920500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3416029655242489432512049391516618255427437185888990367271098953052045962207447065996989513876452857665623627767622316577581890291755024462988493908967542765714069339482699175773514915896166421945480222148232799317898833241320043719789794524573966 (-3895372037337097407236991/990062500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3431490853239415876224270472105037860474496435159186563023080662300291714026723822837073035638790455295866662923139239666567255134260682173738170733739454998982893308548081488000773268693474005242537073357670901780712095333597997345703958229069954 (-3913002852523297339063521/990062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431112938312046376511929865648072299919714806728812449770068167061999677851341154325382511466518319456672288405563748809108228771564294722403156700117540388336024110928928027307627194109476624822118976390137444218075928346310591687422702803443842 (-31300575141475233126138177/7920500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3431315062499543159500988578892244772108249404805157809777526889547103927272261952550523522372574560793422431741319300907650912239709969505818574577738426400115317324813895041404366847030798336503028806793041728707211123359903221711175967659380866 (-31302418890129318616029441/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431088870947453083920147000621298844686061391121249476258674488620087693956505983861389920852790484622168645326617737529278430050558928923347846161726335686432298978300668146675169642343259386119241507662375118042713240221020323538379934494826626 (-15650177701669163784123369/3960250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3414455170334526339107852842915115732927750902841078360584414049009576929278098031930821251973247698918051027022392171697425019181770773977613127527999440661322458193412780409049240808692719097420290069837955651996386049104847867142374475333546256 (-1245944528482212088422567/316820000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3431278857264927314096997445603878145170832469577834798860219354036760197390752597984538601230537796748153792104195804884975036909488674441565748862600030907723419930235513583425618727631225180281853119547268391190788982330822711676828860836655377 (-15651044570003136778831773/3960250000000000000000000:ℚ) true))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (511/160:ℚ) := by
  decide +kernel

private def supportIndex_packet3 {n : ℕ} (start : ℕ) (bound : start+n≤142) (j : Fin n) :
    Fin 142 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet3 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex_packet3 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex_packet3 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough142 : ∀ j : Fin 14,((model_packet3.core.support (supportIndex_packet3 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet3 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h142 : j.val<142
  · let offset : Fin 14 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet3 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough142 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet3 : ClippedChartTree 142 18 4 :=
  .leaf (decodeClippedLeaf 16 3429132459884686734702190979870212722579526749139879148484978764657739903937271554462378419074457480947698508533663927767530202253725237763107185355632829775295715758660907483539199802614825030367550954276633439735540532498171776058270465722409089 (-31282507562963275004605203/7920500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet3 : packedTree0_packet3.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet3 : ClippedChartTree 142 18 4 :=
  .leaf (decodeClippedLeaf 16 3431649635333098970682567017625004051073128560208383696074289145444635380351091627154534859357950152247647956056840099312509098560432968733063123619865614243105434777735617765618897225619836617804581527940654021061819715496668878098041617292374274 (-7826367798989350227903807/1980125000000000000000000:ℚ) true)

private theorem packedTree1OK_packet3 : packedTree1_packet3.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet3 : ClippedChartTree 142 18 4 :=
  .leaf (decodeClippedLeaf 16 3432194380855947767874438192501799418907538842420067572418128951319205100083310308176903551731596450376392292776669937275451809552297483874362211152748960462071385639107489247448196785076091687120765753879981881276534180465662450557967081587634307 (-6262088134380021056214543/1584100000000000000000000:ℚ) true)

private theorem packedTree2OK_packet3 : packedTree2_packet3.check model_packet3 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3_packet3 : ClippedChartTree 142 18 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3432024216253252718811001538051832202647859393764183061038365210382090725221658365574431866044518070864105120916591627821920815561434398120835306454359147560279005090260402242122640422961533957063980174569435349609037693723202657699686633728815365 (-122300342853727198191573/30939453125000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3431976133617927604588242646862376067905180126387797959488705322434937906243130366995638747669873110581924886877334600969453059642643656324761924490972303627582753868056422100769569810995437251998949374271045609004823564978846987659475720175898753 (-78271123406092465238703/19801250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432617304880739258634851369810022418164442619253996489698332121239856593951946780050185612908423220945485946599489903856367569586272852374980969716676405972795334530826386472255432892156012946004741458798573497859648655685015833717419398187720969 (-7828574851947880886954757/1980125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3432350532209561837669033396841297909372631499297338119982371335371268767209770739428171555538086121422067719715751224901376042860946694575692295471097234939278319516616735861043367557766338134345826504980328642190665377206353870954651066243920133 (-6262372973023359892030227/1584100000000000000000000:ℚ) true))

private theorem packedTree3OK_packet3 : packedTree3_packet3.check model_packet3 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree4_packet3 : ClippedChartTree 142 18 4 :=
  .leaf (decodeClippedLeaf 16 3423949302868897295222168505167847999632919008891734690413242077162544774480188921161398380650853316105724878445859480532156482236671341150424633521883596160879351732754547967671382531109038869873941363064279407672117043076526504466442689114714373 (-31235224425470575458249663/7920500000000000000000000:ℚ) true)

private theorem packedTree4OK_packet3 : packedTree4_packet3.check model_packet3 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5_packet3 : ClippedChartTree 142 18 4 :=
  .split 2 true packedTree3_packet3 packedTree4_packet3

private theorem packedTree5OK_packet3 : packedTree5_packet3.check model_packet3 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet3,packedTree4OK_packet3⟩

private def packedTree6_packet3 : ClippedChartTree 142 18 4 :=
  .split 0 true packedTree2_packet3 packedTree5_packet3

private theorem packedTree6OK_packet3 : packedTree6_packet3.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet3,packedTree5OK_packet3⟩

private def packedTree7_packet3 : ClippedChartTree 142 18 4 :=
  .split 1 false packedTree1_packet3 packedTree6_packet3

private theorem packedTree7OK_packet3 : packedTree7_packet3.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet3,packedTree6OK_packet3⟩

private def packedTree8_packet3 : ClippedChartTree 142 18 4 :=
  .split 0 false packedTree0_packet3 packedTree7_packet3

private theorem packedTree8OK_packet3 : packedTree8_packet3.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet3,packedTree7OK_packet3⟩

private def packedTree9_packet2 : ClippedChartTree 142 18 4 :=
  .leaf (decodeClippedLeaf 16 3432572660440356650866709749936075565270705277212096497252829793363196018426742494341954563201297157660212172949753702503771069509255543966462822085587889941958040179703497167252396095146178002876133823260987447590142620663625026366178422621626496 (-7828472813986739319070557/1980125000000000000000000:ℚ) true)

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10_packet2 : ClippedChartTree 142 18 4 :=
  .split 0 false packedTree8_packet3 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet3,packedTree9OK_packet2⟩

private def packedTree11_packet2 : ClippedChartTree 142 18 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3432470738797873213528956705941804282984219538699257130245499100946010395407564065759166223593554570144017430936552456651569534856403687339830769918055196077968459287790538823341414576319686738108002995067204722120343371416327031158901249904128257 (-3914120183976482656017693/990062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431629969899908143889194975263545843052082852202018043570471836526998960573423129855147295225768540199116232585536174552707384609100505779755648592342184349925448394628751594390095917355144295803377267750025649872781299471583313948457015707738240 (-31305291220274262368819829/7920500000000000000000000:ℚ) true))

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12_packet2 : ClippedChartTree 142 18 4 :=
  .split 2 false packedTree10_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree11OK_packet2⟩

private def packedTree13_packet2 : ClippedChartTree 142 18 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3429207579234782247080544024978688121087899613064633550654596638750738140463763101782749175296714233504845223652621484900976142189802428368281471791285835991094785559967973399441255807028121070296612133905914049797076855478194706762246078625366145 (-31283193068228066836775763/7920500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3431956025386903313447152638833084100645154678558202760298927421791614032278843017362688919554871686915707262875557439616586279237022448841173808184671020449148103566139260915848052526359019170823738396127151056795212882392660392514380158318559363 (-31308266359979998937305329/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432639158256165715773333360048478158530853429999376805630064373573166213604834203908214241234790401005918889237199409412016844633994016514086945226724412578069980994790439446592949161652514940631091231637176446150480887769435280995932039018623237 (-31314497692688292391508547/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3423204282490679963176335938893198909322039368213545624953072993253545949228349596356864034983173124060438649442297136210561429891460241326757144255788140885155052248332573002328482707548886693392704276642426166693727787291315185107388307024818434 (-312284276847858271263831/79205000000000000000000:ℚ) true)))

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree14_packet2 : ClippedChartTree 142 18 4 :=
  .leaf (decodeClippedLeaf 16 3432564455656972446029818581977738614299175849384799167807140546405455831963988504310851486736943638224111571646254291187074533409892666467868129340976119974511612911621599232047922131588856952174269196359695033170488335266882206014631598650228864 (-6262763215591362808549047/1584100000000000000000000:ℚ) true)

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree15_packet2 : ClippedChartTree 142 18 4 :=
  .split 0 false packedTree13_packet2 packedTree14_packet2

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet2,packedTree14OK_packet2⟩

private def packedTree16_packet2 : ClippedChartTree 142 18 4 :=
  .leaf (decodeClippedLeaf 16 3432615090891572196262505813893279054797884224167227457585155748517619403039785298172364144298384464162591272623711067047089959483157986743662971202022397680105873594077630606342681423223378791209012535417296580233440887683720755374203498158797070 (-31314278548060974547262907/7920500000000000000000000:ℚ) true)

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 142 18 4 :=
  .split 2 false packedTree15_packet2 packedTree16_packet2

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet2,packedTree16OK_packet2⟩

private def packedTree18_packet1 : ClippedChartTree 142 18 4 :=
  .split 1 false packedTree12_packet2 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet2,packedTree17OK_packet1⟩

private def packedTree19 : ClippedChartTree 142 18 4 :=
  .leaf (decodeClippedLeaf 16 3416029655242489432512049391516618255427437185888990367271098953052045962207447065996989513876452857665623627767622316577581890291755024462988493908967542765714069339482699175773514915896166421945480222148232799317898833241320043719789794524573966 (-3895372037337097407236991/990062500000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 142 18 4 :=
  .split 2 true packedTree18_packet1 packedTree19

private theorem packedTree20OK : packedTree20.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 142 18 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3431490853239415876224270472105037860474496435159186563023080662300291714026723822837073035638790455295866662923139239666567255134260682173738170733739454998982893308548081488000773268693474005242537073357670901780712095333597997345703958229069954 (-3913002852523297339063521/990062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431112938312046376511929865648072299919714806728812449770068167061999677851341154325382511466518319456672288405563748809108228771564294722403156700117540388336024110928928027307627194109476624822118976390137444218075928346310591687422702803443842 (-31300575141475233126138177/7920500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3431315062499543159500988578892244772108249404805157809777526889547103927272261952550523522372574560793422431741319300907650912239709969505818574577738426400115317324813895041404366847030798336503028806793041728707211123359903221711175967659380866 (-31302418890129318616029441/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431088870947453083920147000621298844686061391121249476258674488620087693956505983861389920852790484622168645326617737529278430050558928923347846161726335686432298978300668146675169642343259386119241507662375118042713240221020323538379934494826626 (-15650177701669163784123369/3960250000000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 142 18 4 :=
  .leaf (decodeClippedLeaf 16 3414455170334526339107852842915115732927750902841078360584414049009576929278098031930821251973247698918051027022392171697425019181770773977613127527999440661322458193412780409049240808692719097420290069837955651996386049104847867142374475333546256 (-1245944528482212088422567/316820000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 142 18 4 :=
  .split 2 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 142 18 4 :=
  .split 0 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 142 18 4 :=
  .leaf (decodeClippedLeaf 16 3431278857264927314096997445603878145170832469577834798860219354036760197390752597984538601230537796748153792104195804884975036909488674441565748862600030907723419930235513583425618727631225180281853119547268391190788982330822711676828860836655377 (-15651044570003136778831773/3960250000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 142 18 4 :=
  .split 1 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet3=packedTree26 from rfl]
  exact packedTree26OK

private theorem numeric310Signed323BoxG2S15Grouped4Support16 (p : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(511/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (511/160:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Signed323BoxG2S15Grouped4Support16 (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet3.core.signs i (model_packet3.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18406577529/7920500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((1835873729/1584100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(1242384336479/1000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)=(1242384336479/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(14105619797003/10000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)+(((1681776432213/10000000000000:ℚ):ℚ):ℝ)=(14105619797003/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (511/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1242384336479/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(511/160:ℚ)) ⟨1242384336479, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14105619797003/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(511/160:ℚ)) ⟨14105619797003, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG2S15Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1822282051/1577900000:ℚ):ℝ) ((18421894251/7889500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((60969263/52700000:ℚ):ℝ) ((613807863/263500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1835873729/1584100000:ℚ):ℝ) ((18406577529/7920500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG2S12Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG2S13Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG2S14Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG2S15Grouped4Support16⟩

#print axioms solution
