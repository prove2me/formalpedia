-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Off20MaxS1_Box323Off20MaxS2_Box323Off20MaxS4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T16:43:57.443491+00:00
-- url     : https://prove2.me/submissions/16b40245-becc-4027-88fb-dd049616232e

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

private def supportWords_packet0 : Array ℕ := #[407675942329114087827415949824246986341328025517754668335454110365488972254451702124322133574064068828549696103035647726292019891078377428114401802676700019098092801595572570770656053688010454791417470075713037605544380862974679921324741415128659522951540380777799822946914197643498498235377238778644964809374573036785170499786576566472223098056066558065497531199203000752383748199760753363555864671259249060124948,
  875218515746811713699361999024872461717747282827026994464774789525786729528787875613968201464761604237951516123313653107574937639701966889170932707702626475076501951650246996536229256719663207236510977124474464271488933735799493930408929578003247580608041127706658951833614950834091356811419400911482581972416689521437322869215334610398342945051906154963761397484365502512401148616677780981471859813368718655005458,
  949816335751588567164826615737327611192882301153198095277006091229286156983446038462560067021819455749263462057760392048913776532174403081136853917892045312809286731674871913072753047605899291851666009333852680143474106484485990266874295032019176274162302762583462041769658196706042038752931396738767234688791097029072220283777869828326976693069522692502871947940348905475716067674569214021749830100592705397177636,
  882884980507587749264770919321755529638308694465659348050977031616791154684864481990970651325715530713691136489599979985114418271645568642750272119589510290803423447890775829849006857041794307080890806204198686017821834038140237900651468513111159190707369407833618980039926504305166718518441245403169933423134698105784142864881603850251255714919219333943390737524419116539518670312952428607971384562566550016922644,
  953717659445678159375687405973526447771501566442414930958032100240089588533757192109577749826751160737579246888486489516399083012674166314847720421995962895992362539015396501886647697704871804689949367209455767075134226260260841591606977622380989097012671477745634465128394094774502704613746053821874043437298639954112805672847348575681180277814364236368476309740468243995220010616610380249113723476591747819909762,
  870559064474233347306276819148728459269628400357706310468102195592804656357368612429357374989700412824837143809295886973745122917423741275624158455784468525251893023249644202518248454192434573035619022044746482644964487307983351440471948059106798266020576756374713957614410838932914893038733449145634849648196957219903646103815643303425108740665280001221591683310152102511088146391538901610104936434645620916846812,
  953412109902198205022180836490720515506444120001364764791511605523743066561395261651519981823463147378158638125334451781831036190193024109020086416058479211190630450996094667127631922711869729125976101524161481983532148432030027688395580790691254212983747717006214214424962957295162808739417145724046418702233425081294253204711987721867216855419805343327651715941080841806150699785236925983381313101005268384636109,
  455859421224187396373759511026600088786136328581383606673520052688639303499268723654410613689119683643511949989158909766989852001092579684353104773794346830856754356902536068436072240472005154881028876339942901371065322477200980650469069287410914092770720068568147564948948498988176510768388898250850308305021259018366972894119402257619332000076307216051357673317141270208492920763727464606257368178511964385057480,
  27587179175717733033592106254378577271899239909576439872962489102546707557994178623314323549176229290044843503912310065895866206724672157713678944907040795030699007946371893459750633490571659671249432689414082023964473251731332507192]

private def model_packet0 : ClippedChartReplay 128 137 17 4 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(287085237/312500000000:ℚ),(574100843/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1240896017/312500000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996184756881/10000000000000:ℚ),(2194706797/312500000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983584513339/5000000000000:ℚ),(37794557391/1250000000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9934708814601/10000000000000:ℚ),(3775525021/125000000000:ℚ),(37457906751/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995973861493/2000000000000:ℚ),(6273569151/312500000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996184756881/10000000000000:ℚ),(2194706797/312500000000:ℚ),(574100843/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1995973861493/2000000000000:ℚ),(6273569151/312500000000:ℚ),(286784471/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1240896017/312500000000:ℚ),(286784471/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996187285537/5000000000000:ℚ),(4388881693/625000000000:ℚ),(4384818551/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4988030545371/5000000000000:ℚ),(12545621859/625000000000:ℚ),(4384818551/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996187285537/5000000000000:ℚ),(4388881693/625000000000:ℚ),(4384818551/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(621360529069/625000000000:ℚ),(25247419089/625000000000:ℚ),(4945287061/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124590595513/125000000000:ℚ),(3775525021/125000000000:ℚ),(614885039/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(614885039/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3775525021/125000000000:ℚ),(-27833278649/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13650748583/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(13650748583/2500000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13650748583/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(13650748583/2500000000000:ℚ),(357442797/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(13650748583/2500000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(13650748583/2500000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(13650748583/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13650748583/2500000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 137 17 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3291350444156286145221043900530116554459063303749281717045340655651399775128494375260455659956044058446899747617006038639179178197062886104801331219165383295444986317630746084950196238576897626449716321761764816816979268192072183286541795653329025 (-4876953682195527565377849/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292053815491229914659850416200692882415765071717473362240793589549576165130681820545416715837354190261957066534017519235110303250950107892424517628241661450802532594929679952257293362900377783958054936275389503550963237342978666560945180202914050 (-4877995875419105401754913/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3288714442606926018168308034543080125055496967921466774180046638499323463017954295668639084088390770122804121091116540448441140623110107204818710030469329525014041822385925747950992741614535618049426218779402027977192313272536714024358117818388737 (-304565484426594577751031/80406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3277084904497356083744681876908863472053423685049356247358034373391500944333918118541833266253932589646348158775020008316476776100582545298897669504491391814973028062871510160503257938079421276271996437865442114072378458497252266074937688110719106 (-4855815906817913702656521/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3292149303541663254684579616495336152516129254979519573154534287003303321932342810435099283367680106404512749531934801355542573917526832375668850074102811456630267959501815065357062566200365635337995423932638254062343555833616346065427151049478272 (-4878137307987625598627853/1286500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3291272746159984185327118378470724147954398622108067765071447740035492028535821960179974940899270261546032902751378365591343242603434825321233855052630969794343481405496847347790783559285122808611205697685207735740078935397088538686843754335015041 (-4876838517019837168258261/1286500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3291947491917342609081500333894542520781563243773688438057814941983933404144133670517643927203388488148662417070182918122844203911599617449229026146321671752677930961676876847961461340048623239656487916679663359322801589322088318999029824686596225 (-4877838406618120388663217/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291923685022063175115746425833775619209535369439473103379548751718572880344241344678341269836408788400574159786213563847819724778303981351256152570290027505125771085914962449479758881386902718968027895482710853387655939014247539093216678245191946 (-243890152255061665110693/64325000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291808114787536734031196050670841037763498349416849875214632846955607467165740351490535634044598772884964399544754000248186563444476448710925597501609867786172126629699228242901427602207394757783747955985869197246905262221595524601870239332716802 (-2438815891578834631448223/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3284929484867531286849935689298497014410545091190866787820214538865001494199317079947546797967131167504259240275055050569225590469920058858473609337524495122485295345296521289975542215263500910541130131882968584682036187587362925795227956520677505 (-1216859855141681947105461/321625000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3290771160402430089473585513396966705119120485597700036145898609971173447372007399728021199176550923309534122573867716512616968043653814781982512024289473657284637106895739717050542287935460975068624432112300215421040955650163219333759721350779137 (-2438047649422613853256887/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291858437458959990679598711682758395918273356059763226561547337271721528725999936273801857800947681155647638309228548127950422336608186098270432348492434006213085760385401994459693435827854472675967761021287808114041931541386698725477110817640705 (-4877706305115008891194019/1286500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3292111900148203679638029750868015026582265120659424825929807954248752453901590334013094775451809056747524446939057785213754166566079353309974643243991429284415616962543026614521679889615745370272503861322122192883570919842367179932409890152009987 (-4878081855426464217014699/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290162730132360867684735517927720079092414889630782333854429673821943613710510386211262592342037501920139884004174531735192221535361237090865257373185624871765847667722176450572685827160097317201499359861545953912863656495324273681881369377919246 (-4875193835255218606354827/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3288890311487592990256386595003085961214616558527144611065649680177860972377079480202011479345707241030836697302109737440802153058044313469805640003925390903266790022052809397834517696328652602476396457924827623185094963391712086421842581458215040 (-1218327076644845101348077/321625000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3276003227531072394423948518985739726782886674223472331515258239791110480815421126005152017448022412565017323425497939948116580127008871051719490969260556240803691831052688433580001934348875537288880227583302628667002570747089553968276369774956815 (-970842564252692725268859/257300000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3288771016541879666668301333821413464913902830319638121847801325204000291256385299195010329232613909386519658073271535648249588635119001339326101909917667819035658798655194950032861502043397797824172327304901608721990784775227208330324234010865794 (-2436565763652633767982731/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291079139319048582845865083303400659849748914752002198650543281383703465714467662295460702992215813016960719407396706724162437688256033588647635015080572837072372773677690420314939814342820626305681723818901175791844488340765518982954461671211138 (-243827588514210640780587/64325000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3274148503688407848568581976265887799562998961297495081092019007986230135799050202477449084805276140237354783852892390441373070857566105751346235906227557481200464918138587453297423949984835686776329685304009513039961854940385693040863293534302338 (-485146464578642387845083/128650000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3290941950131478293366196700143142160564389565038580242514923781240223418072165518056684044833742794204069072938458635215041957921078036159543130510940392509415446702396357026184781939252082602139128775318022371310400192716490718629125383843107077 (-4876348319223284592577269/1286500000000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤137) (j : Fin n) :
    Fin 137 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough137 : ∀ j : Fin 9,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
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
  by_cases h137 : j.val<137
  · let offset : Fin 9 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough137 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 137 17 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3291350444156286145221043900530116554459063303749281717045340655651399775128494375260455659956044058446899747617006038639179178197062886104801331219165383295444986317630746084950196238576897626449716321761764816816979268192072183286541795653329025 (-4876953682195527565377849/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292053815491229914659850416200692882415765071717473362240793589549576165130681820545416715837354190261957066534017519235110303250950107892424517628241661450802532594929679952257293362900377783958054936275389503550963237342978666560945180202914050 (-4877995875419105401754913/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3288714442606926018168308034543080125055496967921466774180046638499323463017954295668639084088390770122804121091116540448441140623110107204818710030469329525014041822385925747950992741614535618049426218779402027977192313272536714024358117818388737 (-304565484426594577751031/80406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3277084904497356083744681876908863472053423685049356247358034373391500944333918118541833266253932589646348158775020008316476776100582545298897669504491391814973028062871510160503257938079421276271996437865442114072378458497252266074937688110719106 (-4855815906817913702656521/1286500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 137 17 4 :=
  .leaf (decodeClippedLeaf 16 3292149303541663254684579616495336152516129254979519573154534287003303321932342810435099283367680106404512749531934801355542573917526832375668850074102811456630267959501815065357062566200365635337995423932638254062343555833616346065427151049478272 (-4878137307987625598627853/1286500000000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 137 17 4 :=
  .split 0 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 137 17 4 :=
  .leaf (decodeClippedLeaf 16 3291272746159984185327118378470724147954398622108067765071447740035492028535821960179974940899270261546032902751378365591343242603434825321233855052630969794343481405496847347790783559285122808611205697685207735740078935397088538686843754335015041 (-4876838517019837168258261/1286500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 137 17 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3291947491917342609081500333894542520781563243773688438057814941983933404144133670517643927203388488148662417070182918122844203911599617449229026146321671752677930961676876847961461340048623239656487916679663359322801589322088318999029824686596225 (-4877838406618120388663217/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291923685022063175115746425833775619209535369439473103379548751718572880344241344678341269836408788400574159786213563847819724778303981351256152570290027505125771085914962449479758881386902718968027895482710853387655939014247539093216678245191946 (-243890152255061665110693/64325000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291808114787536734031196050670841037763498349416849875214632846955607467165740351490535634044598772884964399544754000248186563444476448710925597501609867786172126629699228242901427602207394757783747955985869197246905262221595524601870239332716802 (-2438815891578834631448223/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3284929484867531286849935689298497014410545091190866787820214538865001494199317079947546797967131167504259240275055050569225590469920058858473609337524495122485295345296521289975542215263500910541130131882968584682036187587362925795227956520677505 (-1216859855141681947105461/321625000000000000000000:ℚ) true))

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 137 17 4 :=
  .split 0 false packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 137 17 4 :=
  .leaf (decodeClippedLeaf 16 3290771160402430089473585513396966705119120485597700036145898609971173447372007399728021199176550923309534122573867716512616968043653814781982512024289473657284637106895739717050542287935460975068624432112300215421040955650163219333759721350779137 (-2438047649422613853256887/643250000000000000000000:ℚ) true)

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 137 17 4 :=
  .split 1 false packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 137 17 4 :=
  .leaf (decodeClippedLeaf 16 3291858437458959990679598711682758395918273356059763226561547337271721528725999936273801857800947681155647638309228548127950422336608186098270432348492434006213085760385401994459693435827854472675967761021287808114041931541386698725477110817640705 (-4877706305115008891194019/1286500000000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 137 17 4 :=
  .split 2 false packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 137 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3292111900148203679638029750868015026582265120659424825929807954248752453901590334013094775451809056747524446939057785213754166566079353309974643243991429284415616962543026614521679889615745370272503861322122192883570919842367179932409890152009987 (-4878081855426464217014699/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290162730132360867684735517927720079092414889630782333854429673821943613710510386211262592342037501920139884004174531735192221535361237090865257373185624871765847667722176450572685827160097317201499359861545953912863656495324273681881369377919246 (-4875193835255218606354827/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3288890311487592990256386595003085961214616558527144611065649680177860972377079480202011479345707241030836697302109737440802153058044313469805640003925390903266790022052809397834517696328652602476396457924827623185094963391712086421842581458215040 (-1218327076644845101348077/321625000000000000000000:ℚ) true))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 137 17 4 :=
  .split 0 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 137 17 4 :=
  .leaf (decodeClippedLeaf 16 3276003227531072394423948518985739726782886674223472331515258239791110480815421126005152017448022412565017323425497939948116580127008871051719490969260556240803691831052688433580001934348875537288880227583302628667002570747089553968276369774956815 (-970842564252692725268859/257300000000000000000000:ℚ) true)

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 137 17 4 :=
  .split 2 true packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 137 17 4 :=
  .split 1 false packedTree2_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 137 17 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3288771016541879666668301333821413464913902830319638121847801325204000291256385299195010329232613909386519658073271535648249588635119001339326101909917667819035658798655194950032861502043397797824172327304901608721990784775227208330324234010865794 (-2436565763652633767982731/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291079139319048582845865083303400659849748914752002198650543281383703465714467662295460702992215813016960719407396706724162437688256033588647635015080572837072372773677690420314939814342820626305681723818901175791844488340765518982954461671211138 (-243827588514210640780587/64325000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3274148503688407848568581976265887799562998961297495081092019007986230135799050202477449084805276140237354783852892390441373070857566105751346235906227557481200464918138587453297423949984835686776329685304009513039961854940385693040863293534302338 (-485146464578642387845083/128650000000000000000000:ℚ) true))

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 137 17 4 :=
  .split 0 true packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 137 17 4 :=
  .leaf (decodeClippedLeaf 16 3290941950131478293366196700143142160564389565038580242514923781240223418072165518056684044833742794204069072938458635215041957921078036159543130510940392509415446702396357026184781939252082602139128775318022371310400192716490718629125383843107077 (-4876348319223284592577269/1286500000000000000000000:ℚ) true)

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 137 17 4 :=
  .split 1 true packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree18_packet0 from rfl]
  exact packedTree18OK_packet0

private theorem numeric310Signed323BoxG13S1Grouped4Support16 (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (249/80:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG13S1Grouped4Support16 (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3084356037/1286500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12494430466437/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)=(12494430466437/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(14232853180157/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)+(((43460567843/250000000000:ℚ):ℚ):ℝ)=(14232853180157/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (249/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12494430466437/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(249/80:ℚ)) ⟨12494430466437, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232853180157/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(249/80:ℚ)) ⟨14232853180157, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG13S1Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def supportWords_packet1 : Array ℕ := #[942233856116508627831717716765235365293176811140648053583505848484175652905008527723587104234175072139344987082653079574504218326278784185633408646150130173540056963033718199588722625783821085492719028997139541561847015551981912686978683594333515523694735085027408577720208173671465743215674926527446388986205139572887763679194023471664835093085857199546546368822503520545320224683461840305700346969280161349135778,
  410895763437622761365919085036460686410431168047411788807349895091820569586968279211773001511675535732869270947981714323393097020156392618573239133532576846835770492826968509818387108318075349483413841266750495212134685582695478158684734885170679433153221934663677405150091951752936414546429341248769111366433512446619528864259969528618644161013319947231003515956615443908935284684206480386763691762051959710337077,
  411622084747686806959893799544714163588658264087109931225514125118260539313379536754769248547678084319623043296093290960992517188902363661165902567575189494783777115684946613909287846956948826317354062630956927847542553770744240575245076207716908239938081123691354010401347993617479642624872546577118080571819707907138867930872063703753499998533523256915247710951248558746982651137793826253042879357088698889470996,
  949369426451206254900453837721556603171503371538179815016060017058447651277225944615868899975748730915527432919741859248952094217318423018381000117676318390964260991628972186867289887619131359487511584835657034014012974506312459006718522954186413142377187511593731852729062274597983883773575681728388580834383077399563282405718901427475616519667526383093171425114518518176585433818139754819456853771918705093043195,
  955632509289878986627067348995101131730332286300871684208360099841084965340496858799621096621629409418250296809333150002640060190517551317732415506634138040929532243316453189861958192867776199948936379328806118184771019865683089744925382666180029005950789797204483043790085540035667678932446710329500892820514622167652516317234278481132747004030178189506676393369044781787004876645545719893177386373563344864245952,
  963077594093424368001654715428021427993942724335275849087895389889758289547967295948762633858911010285570119703629024141306025251189247452875672124580522173603335677903992368972204346544004737298284703210564545872882780299577345517584262070246031405239913279972630173067382847276984831943861664052042973968893528274599717332391287580481928388806248120458723511653922065452280493230453731630913282328904622012393069,
  442635226135005602637985490260676076092689775100660360775666966583408259726559718155947704608551994304968228204480899365604508790947292899894572981139659595644495743643943888781421796651899236099636729046885320545760368007401527425642458920620130608096549823509657275382725929021052049624956298295437052920460659000120239077305826439428494774071731448927786150864506273103836428928981931997105900061814731028292303,
  895625321657354037520814946659942385016868643605112395061469134437337555411787059211496128338641561591638884867069047290921004759429350988643961850647649646809118175434937115939350274176695239523607199436154310470505795288767301531603435040020495583172227978110263869841430542970977419784928497633246403448452105591189756848937664912920721177561829240569582996482294138591937499307350471594300594058572556820171220,
  60594733766709020346797000878578233472299086862103634790714576233725016817489137788021963558979960462470126329861677473673722298583776224843522294979448029]

private def model_packet1 : ClippedChartReplay 64 134 16 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP251D80N64 (by decide) (251/171:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(552394751/625000000000:ℚ),(1726031/1953125000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996058116197/2000000000000:ℚ),(3065795261/156250000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999257769337/2000000000000:ℚ),(2132024097/312500000000:ℚ),(551829793/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1996058116197/2000000000000:ℚ),(3065795261/156250000000:ℚ),(551829793/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(551829793/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998516097283/2000000000000:ℚ),(2132024097/312500000000:ℚ),(4260190063/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996287846431/10000000000000:ℚ),(4264548321/625000000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9976585089641/10000000000000:ℚ),(12261746581/625000000000:ℚ),(4260190063/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998516097283/2000000000000:ℚ),(2132024097/312500000000:ℚ),(4260190063/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9942745400073/10000000000000:ℚ),(6194560337/156250000000:ℚ),(959903891/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967850746141/10000000000000:ℚ),(18501904831/625000000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 134 16 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314177375736926547906965845850874994005657708509608075137464491003912684898307822376445668009087148606623499769585682512985071163492273493439111733602959836245440876531681381374811053906044917457969303346511725677993518644153347707128619859464448 (-11833198311218502074381/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3310957428032993437758780444978891808542999647766495662299810467314280304987109684695752880606759334296968741163438141825883570751986962862325686648268544130385355505613625733625616309736635686448921372184441081576094860396634852928552095208460544 (-29554254239043433651673/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285505122050994534285738241238967191491883933091003331274292550866703976258614149447665786956829581269754311052761626530114157598860686112622222907812112480104797049991825864828658178545411151800881137027546135877315431286728443549485219747221760 (-29327061514931287647873/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314241320953461137755781192160586235729956990391732299589172254693770440836930826903058413902661259995587510610154312906918093908296181948690093918909242184413487798194251803900834731460994245068178489840044223359975152395989981503345645123973248 (-1848972897971883262827/484375000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314087487776739489744983900439549995934433563124204590577943668800812296562638264534552720628754893706079867092868813235784864390014585256719841960299868744359867595928720415732506105547793324271677856564208569240316916115609951895606708813713668 (-59164386928329028501471/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313972646856292047203090267560666423195585358963893214499826302681288796978939386512812947266570537067247223013671800048366635285171939569217816659422554674645672198476151570646460000764361489894169160529761909857482947773489919456901903759724806 (-14790584209548942596817/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314106189473469893454630387935100995879016238906113391937170145354346472417562007274404382453471793183579988474582108158666324736206663877337791151783134667719787529318978108190784032728141103026977319504813406497814621014949507603268847794667649 (-3697795046371238885433/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314013774960938637368144817745517667112739291165953014742681708828877640639136379763337281533596811492791962141951710368100353858950837523711740121709803340233897203766378528786062011253258881366459626846872063309669387412407204626660059263815946 (-11832614078402926148613/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307217479391020015819952821166860432146774648412942299144080800146694153611856508745762375013471050340410179165248804985068402383192009093419813461071531170446613781537674683583746193853941678164581437353662475391617684103504648919730277673107585 (-29520870849750867625673/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3312411185414017755511421914180337573943456633674315996456255394528616855621954609478914394998982945473645964371302543739968742971630143497323835380293092477330701741741523420696324786725160381556585343462692298980915645543678684009894821447225473 (-59134461232131155812343/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313614553643701216540108032399186937957711816219344278082943010119748576963090994608196827160535020667223619138059035725770900341303465540044215970359252814405573875131301478925001132517889784935102797157522328682858131053094741782573164272308480 (-11831188560049263709613/3100000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314227568173693280799048978633634784180497168506976530396814690815544830374191217001774813425374531034022585310347230127875395773467897978362309315598514786239348438357633831156579660350473218761469185591976482461533075970273474061308428015915265 (-59166886411676263295997/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312322964457439201430901653757171599179002380960374283860179438542472540787410458669022503162220160028893774142630948993577825997658201291435572554766850089562157580555592410738676123665612685189075448142232453576422844648163107257024134787911950 (-59132885158898495600693/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312761907345028310849067476544079133427354267916501934468398562115889560300560060973473715089249475025815246567132982983223490164841022146128402568498647537528661815209829502314294821315507152527862762137007698845275340549550961086589450733506817 (-59140721716192630125801/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3303180673872127564467249500657479466411894798562904478984927822353221448026845845660002647543585175641458488416159658383664024072277674143964149487535657894397427298284718791287284229999674385792429929534280486687329022778530422963316179195154703 (-11793934899934919119153/3100000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3310660779531524419488507102189954610298242790696050179964536732635578236268970024000045309130751263724437862622048376706652874685642447130537577459497607352233979810816439257994757535879216979250720984678234777695344229766613069060857750160408706 (-59103212187570418032113/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313139119005251099746156236253727800447341198696812850588537231493707142110105073479872799322736061077504972403250149240810136768012899664573629151301467405892981548253865954180368339136571663543810740633616548484752934689827636570669011391099010 (-59147455507975127790319/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3295161553014785520399365558066866015271672785039731406528194491697661864109200528040999239573681263332280579441490059703469342868243751007208315336401664909050047495388936697481884262352083103892027014497617963628158912934085221219741670306238722 (-58826513079780893564187/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3314134762957191621120124481366196019713048363131341799278839195616243434179807846834362596743498647747649186088630532082637392732486295249629961186288096743617115691277619628899795803582547675994685875522383842432817323187552141986262812954480899 (-29582615032160537299877/7750000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤134) (j : Fin n) :
    Fin 134 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  decide +kernel

private theorem supportThrough134 : ∀ j : Fin 6,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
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
  by_cases h134 : j.val<134
  · let offset : Fin 6 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough134 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 134 16 4 :=
  .split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314177375736926547906965845850874994005657708509608075137464491003912684898307822376445668009087148606623499769585682512985071163492273493439111733602959836245440876531681381374811053906044917457969303346511725677993518644153347707128619859464448 (-11833198311218502074381/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3310957428032993437758780444978891808542999647766495662299810467314280304987109684695752880606759334296968741163438141825883570751986962862325686648268544130385355505613625733625616309736635686448921372184441081576094860396634852928552095208460544 (-29554254239043433651673/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285505122050994534285738241238967191491883933091003331274292550866703976258614149447665786956829581269754311052761626530114157598860686112622222907812112480104797049991825864828658178545411151800881137027546135877315431286728443549485219747221760 (-29327061514931287647873/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314241320953461137755781192160586235729956990391732299589172254693770440836930826903058413902661259995587510610154312906918093908296181948690093918909242184413487798194251803900834731460994245068178489840044223359975152395989981503345645123973248 (-1848972897971883262827/484375000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 134 16 4 :=
  .leaf (decodeClippedLeaf 16 3314087487776739489744983900439549995934433563124204590577943668800812296562638264534552720628754893706079867092868813235784864390014585256719841960299868744359867595928720415732506105547793324271677856564208569240316916115609951895606708813713668 (-59164386928329028501471/15500000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 134 16 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313972646856292047203090267560666423195585358963893214499826302681288796978939386512812947266570537067247223013671800048366635285171939569217816659422554674645672198476151570646460000764361489894169160529761909857482947773489919456901903759724806 (-14790584209548942596817/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314106189473469893454630387935100995879016238906113391937170145354346472417562007274404382453471793183579988474582108158666324736206663877337791151783134667719787529318978108190784032728141103026977319504813406497814621014949507603268847794667649 (-3697795046371238885433/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314013774960938637368144817745517667112739291165953014742681708828877640639136379763337281533596811492791962141951710368100353858950837523711740121709803340233897203766378528786062011253258881366459626846872063309669387412407204626660059263815946 (-11832614078402926148613/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307217479391020015819952821166860432146774648412942299144080800146694153611856508745762375013471050340410179165248804985068402383192009093419813461071531170446613781537674683583746193853941678164581437353662475391617684103504648919730277673107585 (-29520870849750867625673/7750000000000000000000:ℚ) true))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 134 16 4 :=
  .split 0 false packedTree1_packet1 packedTree2_packet1

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree2OK_packet1⟩

private def packedTree4_packet1 : ClippedChartTree 134 16 4 :=
  .leaf (decodeClippedLeaf 16 3312411185414017755511421914180337573943456633674315996456255394528616855621954609478914394998982945473645964371302543739968742971630143497323835380293092477330701741741523420696324786725160381556585343462692298980915645543678684009894821447225473 (-59134461232131155812343/15500000000000000000000:ℚ) true)

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 134 16 4 :=
  .split 1 false packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 134 16 4 :=
  .leaf (decodeClippedLeaf 16 3313614553643701216540108032399186937957711816219344278082943010119748576963090994608196827160535020667223619138059035725770900341303465540044215970359252814405573875131301478925001132517889784935102797157522328682858131053094741782573164272308480 (-11831188560049263709613/3100000000000000000000:ℚ) true)

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 134 16 4 :=
  .split 2 false packedTree5_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 134 16 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314227568173693280799048978633634784180497168506976530396814690815544830374191217001774813425374531034022585310347230127875395773467897978362309315598514786239348438357633831156579660350473218761469185591976482461533075970273474061308428015915265 (-59166886411676263295997/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312322964457439201430901653757171599179002380960374283860179438542472540787410458669022503162220160028893774142630948993577825997658201291435572554766850089562157580555592410738676123665612685189075448142232453576422844648163107257024134787911950 (-59132885158898495600693/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312761907345028310849067476544079133427354267916501934468398562115889560300560060973473715089249475025815246567132982983223490164841022146128402568498647537528661815209829502314294821315507152527862762137007698845275340549550961086589450733506817 (-59140721716192630125801/15500000000000000000000:ℚ) true))

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 134 16 4 :=
  .split 0 false packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 134 16 4 :=
  .leaf (decodeClippedLeaf 16 3303180673872127564467249500657479466411894798562904478984927822353221448026845845660002647543585175641458488416159658383664024072277674143964149487535657894397427298284718791287284229999674385792429929534280486687329022778530422963316179195154703 (-11793934899934919119153/3100000000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 134 16 4 :=
  .split 2 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 134 16 4 :=
  .split 1 false packedTree0_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 134 16 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3310660779531524419488507102189954610298242790696050179964536732635578236268970024000045309130751263724437862622048376706652874685642447130537577459497607352233979810816439257994757535879216979250720984678234777695344229766613069060857750160408706 (-59103212187570418032113/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313139119005251099746156236253727800447341198696812850588537231493707142110105073479872799322736061077504972403250149240810136768012899664573629151301467405892981548253865954180368339136571663543810740633616548484752934689827636570669011391099010 (-59147455507975127790319/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3295161553014785520399365558066866015271672785039731406528194491697661864109200528040999239573681263332280579441490059703469342868243751007208315336401664909050047495388936697481884262352083103892027014497617963628158912934085221219741670306238722 (-58826513079780893564187/15500000000000000000000:ℚ) true))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 134 16 4 :=
  .split 0 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 134 16 4 :=
  .leaf (decodeClippedLeaf 16 3314134762957191621120124481366196019713048363131341799278839195616243434179807846834362596743498647747649186088630532082637392732486295249629961186288096743617115691277619628899795803582547675994685875522383842432817323187552141986262812954480899 (-29582615032160537299877/7750000000000000000000:ℚ) true)

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 134 16 4 :=
  .split 1 true packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree16_packet1 from rfl]
  exact packedTree16OK_packet1

private theorem numeric310Signed323BoxG13S2Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (25/8:ℚ) (251/80:ℚ) (251/171:ℚ) supportGrid310SharedP251D80N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP251D80N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG13S2Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG13S2Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP253D80N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229327559133, 10229327559136), (10460292484219, 10460292484222), (10692881390989, 10692881390992),
  (10927081203429, 10927081203432), (11162879142236, 11162879142239), (11400262713863, 11400262713866), (11639219700130, 11639219700133),
  (11879738148344, 11879738148347), (12121806361913, 12121806361916), (12365412891412, 12365412891415), (12610546526083, 12610546526086),
  (12857196285730, 12857196285733), (13105351412999, 13105351413002), (13355001366009, 13355001366012), (13606135811323, 13606135811326),
  (13858744617229, 13858744617232), (14112817847325, 14112817847328), (14368345754380, 14368345754383), (14625318774463, 14625318774466),
  (14883727521323, 14883727521326), (15143562781007, 15143562781010), (15404815506700, 15404815506703), (15667476813782, 15667476813785),
  (15931537975079, 15931537975082), (16196990416318, 16196990416321), (16463825711748, 16463825711751), (16732035579948, 16732035579951),
  (17001611879787, 17001611879790), (17272546606545, 17272546606548), (17544831888184, 17544831888187), (17818459981754, 17818459981757),
  (18093423269939, 18093423269942), (18369714257726, 18369714257729), (18647325569196, 18647325569199), (18926249944437, 18926249944440),
  (19206480236560, 19206480236563), (19488009408825, 19488009408828), (19770830531867, 19770830531870), (20054936781019, 20054936781022),
  (20340321433725, 20340321433728), (20626977867046, 20626977867049), (20914899555243, 20914899555246), (21204080067448, 21204080067451),
  (21494513065407, 21494513065410), (21786192301301, 21786192301304), (22079111615633, 22079111615636), (22373264935192, 22373264935195),
  (22668646271068, 22668646271071), (22965249716745, 22965249716748), (23263069446244, 23263069446247), (23562099712324, 23562099712327),
  (23862334844747, 23862334844750), (24163769248585, 24163769248588), (24466397402584, 24466397402587), (24770213857581, 24770213857584),
  (25075213234955, 25075213234958), (25381390225142, 25381390225145), (25688739586176, 25688739586179), (25997256142286, 25997256142289),
  (26306934782524, 26306934782527), (26617770459437, 26617770459440), (26929758187777, 26929758187780), (27242893043243, 27242893043246),
  (27557170161263, 27557170161266)
]

private def supportGrid310SharedP253D80N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP253D80N64[i.val]!⟩

private theorem supportGridValid310SharedP253D80N64 : supportGrid310SharedP253D80N64.Valid (253/173:ℚ) (253/173:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[941450176676425181352342629659236644064531948518939124076752489171366932912608404574152953024364730999881347963309246698666891419960217836592118047409355866711488196366856319120556421218045040526722683352134061806809433345266170135219608441556433211355825299517376499345516144599967121839151501823897592119878210158686048906560965304253875579432361613300221894553044259509220854312483111747583195811832176778535430,
  412284056322067621607637030303782351963270599028951922619649713713576302393564247774721419783599314633394794286550301607668516653985507505794994685503931258296862718113762176514317620606655780985536566794083622227234692493723422344103641775160023455288919881936773170535440263727307416109063331046445691436505403792255969253059865013662914408259567546535828352222324954280062298250361425662497441031506952764387679,
  415424223589563469426532067047596008115820814158231143754336497697889740922920477417857861584187081292651267451977285397220954810409028926686428335164039157452086267591745979915087078492395645066128153498354221501878311739385761943687543026661209004260501700868179683974711641077311013266746905009776881184817547153020396137563563923486228157548939605361502779145308576988958925448797768384830561561887401158598781,
  942529106752092019782049421161815453297090628379159988258986950414568993811680929731781021842944334797987651102843264961403780819964993727940030682341607840130124695948861855746575353393236834893466817772057577491329803614984963962587142504706129047887110033293289906858658958700180181265211801302519596303372171435266244281151924955171809412981779890325126169897088257717753208822945021135466391588049275058640872,
  955532763413493649720766544674173628076246952287090585210307713570108045448830392700048871036621710849629751031164221459034162518199773441205943569554039898039572151222804849637175227427670590096197759396493982884384513894691969256904032890641258118664508808971942039253819334088925464220302772320966167312200676591010609000669519155664787625972057623633463898861202784884840120114571078842265077464540467750649965,
  954008005377543352822610843917823595965116230377629347501479821323140219192372370840928975829352027317538056909114186004000264940477969818871031859844784946211263926389892788247880002155743403798915527946339362313862010881312541550391112228379537941049309489495033853329101461682846389456908977353786863721695566794760015032116230290227237138307558799315659448320056640513256986305538836619674633252730928251892435,
  960065831380701822600179768298487168517418254900467238657297339758761441227800403557587524037933410883336794387277560026446359912047773147636998697108268413833824957480133741884688927931774839070899783996224873326548856368539996289661781883457139273657956044607987041140096641175779427812572015282113100086222667114830200884532802220927474372642075520256823700124313765132431814453376693305757362116683036310292524,
  948436132217103689573027727370129702839646876694460150142423401971508036883612289195749346007917007315297757506499066124660644699969114964480305606399602330323970815576326514334544442576971810575464074158410290577523292015340879725449573291396809654993764736015690266252917513419369055544782283593161800274901084171286833936303886631569945353855240441652650980928028438961958247712967850410301199510193718429285422,
  941961804389874074436866526822135915965003233836326993981667853847633518782426135004013373871451602545654608789380176524219641621424906480093701099501857762048452167656218147734324621668106250221293435096935029622387966396844898814656297414964893449888182677783839838589441782767143519550823498317339488306703320470476339983745510089816913284036584031119114380198658509930231591280439134421178058856155576230558508,
  469715133106909892848613980810466176536324290337696321225638669477672622699712187675053671126572876946457175453188988209590164578114834276898049784974187665536196359887528374835710649156755519247811640682498745195079459639025075278432811836070866102283519393080744011121561390061575188601869152432524755011891093292631370861773858708122237469585411511625139111051830651066111842735602355111896023603591958196276225]

private def model_packet2 : ClippedChartReplay 64 160 16 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP253D80N64 (by decide) (253/173:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998243384477/5000000000000:ℚ),(2012493561/312500000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(2012493561/312500000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499121471169/2500000000000:ℚ),(4025429261/625000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2494399935297/2500000000000:ℚ),(2342630883/125000000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(2012493561/312500000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996228401989/2000000000000:ℚ),(2925764263/156250000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 160 16 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357818071571968226400017875713701721052486261847110013237081423806588098124509870607430480348446364434331689928180819237179316174293779403081313527521332947682933503000077784426156723384412018798348430667526649957332370294619077570698518081126656 (-104903894839397885331473/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348900774379903876327178381999431227229354971747268946228794586755272547088759942571190932394857426317177492186415376441351643762760441439108592615351678329890753406834225702378054197286179612341228231639729393918703062230035180596394474789486848 (-26156325416021040862563/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335808154087875657989807656604024536072965005275173405097274352317085944029850355172846661516519440100857077334375240107424870223392783910727504121118349069189798007302758789929468767913323965912415522089733065864814729631836650609959346014339328 (-1628379182714953328179/423828125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357894649550220744348114436797652557534487670605828005485544922937368939500875497564702506908734463650165569115884530874129134174955460182887418593137161496951299293059662830437648477752218243832312251197420543612843199489881820402485165225226368 (-20981257486586641231497/5425000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357545438341230424155195647920854599561637948702268505586574383173749900725276525534029306131365776291179134453570401535287825052563425191777867975637625168744988439595494854509202934862741720212769776643501897746398104418254359257042212998168836 (-52447687878840067646729/13562500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357756574766983856002039610407533655398891084910712057480397755071319999857002697505027775490927845453898659966496430476288131049118954045976575769897081974158817932016138458220004476402069570152293083371134842090209839288726533629657854330658945 (-104901972271581344025231/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357820467889655014488694163468969065412637458461953216923989937483105644615917669499277273221228090922948006324032460218641875101773415583337893531188404204392088598908572204833038854979162593370668881432363313469794309764812852631682937421906185 (-20980793551510467942049/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357775068088262490716085225246718835209888035250069720670495698421421338577431612020015287007309998725001855646201463915938693051075946072720684848055880831963349216916397475445069762478509776539526444018974348771199585582690729327477127677153409 (-104902549709323478228293/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350335178890914248797720264684905571533763472368363480232648799159892627797517994548065683422911025914044118660170936190253985897505041864497014980714300987700548668511229780788384667251130298666692601512494648853064203862436693926826572255068289 (-52335057753130217977689/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3356404374371403632660823659764377306145822996454361605157812461158224651789485126725374117164484753032720011952138442838867644432132427815393580516561644531744416723854479217174924048857447872652207985893068461631318933927739202800366575438258305 (-52429864445409252566759/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355339393488133837981732151472069349759071273899364226985455843680849898001339742267442164001123917502574734849322429796751928265234593776513024754742331130629232452526284753605236959592507686149731290629930652382000074502190575864435359013335169 (-104826456458472555586719/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357808616535877643441966557137911982391707838305189572500787316803878734105771888804177551715894888814751747098219474261413972104867125669200049216206207976704683392400037021880538573516123288594745512498000152079179419433888952585713762634674304 (-104903597082094553293469/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357583518954905661948108787754133692122750380005816635355441769867457357109716724111840179082872022755010458753852400844346833069078483304482817163293010110967708539385088243846051414656152396854779528619868215169296914241846810776173428627050624 (-6556035330318719773851/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350528942013438576300412476430195192818975470535062174628318671702408467945134022892233456498167859656336340502418507576165276279974281435317902444855206418504231354842395801384890718981869285349415836034778917279439914271326905846793283044593792 (-6542260565656208583807/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355969025960344187419813878688861436942869753627245900592580360637785101688828104655433508473048823322552566636159338471190015457920622753334089172754257647527935248160162490438870046272566099309986592192888911769545694145118433029302588409516160 (-52423063685202545755281/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356734753649007550010553229962676497247621436953112906894826866358356870364766493541097397317788098303558248808120854233047305335881980968688936681865654286477061803935638185628566040378989198557661265269585689031692938474336958162918260219396353 (-26217512377019141688367/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356963315471853510069912860031332407250639662830732877015801383089147410619590521050492073663509910527171343388410546897057030583703919399000842869991049462784583465111019371561836051709199459438510383023277821937109807770597633979328269073596673 (-104877190639401538993371/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3345091280431150333469601367633103927250570099051108057294318277996350359341626286339631067913180834636236549174789401774670302116618215858268501707687487270199468125518517885457611954595119186920431875007267866035277544899805798759309991403667586 (-104506289246462558555697/27125000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3353623734212098953845603212105019201241076273272051990883680727285847774549015557973638743325339173148886321667580764807976043108843407925629029968940513276614363056321840803776225272635618534193708776518134780031516698820886550351326841903353986 (-26193214026683288065233/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357196748070866846857960381484522768421692562896594161028496395008488178628917304978277480758051223513483169045218167441043722998597384112062109149048440885647572845580633367973077322478904536225172894075199990594669625747285599329354902377545858 (-26221120405284561821733/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3339867620437067811423705651972374618488723046447337513035118240606505349624142161136641468040804066282355488429389723114064481175500845200315797510880519756522389843237583385305356635084288999689323707639343240590262880793040781512154995133210754 (-26085773085020485909881/6781250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357307161012980126579873919360233078034166123328982451729762145606713833599490975779938137204169099011131127438042517561739810459310898957516746930851885086495110954483760916723491053035343916758360472767979484356501043088262859259880667456291075 (-13110991339698303263851/3390625000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤160) (j : Fin n) :
    Fin 160 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough160 : ∀ j : Fin 32,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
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
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet2 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 160 16 4 :=
  .split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357818071571968226400017875713701721052486261847110013237081423806588098124509870607430480348446364434331689928180819237179316174293779403081313527521332947682933503000077784426156723384412018798348430667526649957332370294619077570698518081126656 (-104903894839397885331473/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348900774379903876327178381999431227229354971747268946228794586755272547088759942571190932394857426317177492186415376441351643762760441439108592615351678329890753406834225702378054197286179612341228231639729393918703062230035180596394474789486848 (-26156325416021040862563/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335808154087875657989807656604024536072965005275173405097274352317085944029850355172846661516519440100857077334375240107424870223392783910727504121118349069189798007302758789929468767913323965912415522089733065864814729631836650609959346014339328 (-1628379182714953328179/423828125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357894649550220744348114436797652557534487670605828005485544922937368939500875497564702506908734463650165569115884530874129134174955460182887418593137161496951299293059662830437648477752218243832312251197420543612843199489881820402485165225226368 (-20981257486586641231497/5425000000000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 160 16 4 :=
  .leaf (decodeClippedLeaf 16 3357545438341230424155195647920854599561637948702268505586574383173749900725276525534029306131365776291179134453570401535287825052563425191777867975637625168744988439595494854509202934862741720212769776643501897746398104418254359257042212998168836 (-52447687878840067646729/13562500000000000000000:ℚ) true)

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 160 16 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357756574766983856002039610407533655398891084910712057480397755071319999857002697505027775490927845453898659966496430476288131049118954045976575769897081974158817932016138458220004476402069570152293083371134842090209839288726533629657854330658945 (-104901972271581344025231/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357820467889655014488694163468969065412637458461953216923989937483105644615917669499277273221228090922948006324032460218641875101773415583337893531188404204392088598908572204833038854979162593370668881432363313469794309764812852631682937421906185 (-20980793551510467942049/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357775068088262490716085225246718835209888035250069720670495698421421338577431612020015287007309998725001855646201463915938693051075946072720684848055880831963349216916397475445069762478509776539526444018974348771199585582690729327477127677153409 (-104902549709323478228293/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350335178890914248797720264684905571533763472368363480232648799159892627797517994548065683422911025914044118660170936190253985897505041864497014980714300987700548668511229780788384667251130298666692601512494648853064203862436693926826572255068289 (-52335057753130217977689/13562500000000000000000:ℚ) true))

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree3_packet2 : ClippedChartTree 160 16 4 :=
  .split 0 false packedTree1_packet2 packedTree2_packet2

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet2,packedTree2OK_packet2⟩

private def packedTree4_packet2 : ClippedChartTree 160 16 4 :=
  .leaf (decodeClippedLeaf 16 3356404374371403632660823659764377306145822996454361605157812461158224651789485126725374117164484753032720011952138442838867644432132427815393580516561644531744416723854479217174924048857447872652207985893068461631318933927739202800366575438258305 (-52429864445409252566759/13562500000000000000000:ℚ) true)

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree5_packet2 : ClippedChartTree 160 16 4 :=
  .split 1 false packedTree3_packet2 packedTree4_packet2

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet2,packedTree4OK_packet2⟩

private def packedTree6_packet2 : ClippedChartTree 160 16 4 :=
  .leaf (decodeClippedLeaf 16 3355339393488133837981732151472069349759071273899364226985455843680849898001339742267442164001123917502574734849322429796751928265234593776513024754742331130629232452526284753605236959592507686149731290629930652382000074502190575864435359013335169 (-104826456458472555586719/27125000000000000000000:ℚ) true)

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet2 : ClippedChartTree 160 16 4 :=
  .split 2 false packedTree5_packet2 packedTree6_packet2

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet2,packedTree6OK_packet2⟩

private def packedTree8_packet2 : ClippedChartTree 160 16 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357808616535877643441966557137911982391707838305189572500787316803878734105771888804177551715894888814751747098219474261413972104867125669200049216206207976704683392400037021880538573516123288594745512498000152079179419433888952585713762634674304 (-104903597082094553293469/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357583518954905661948108787754133692122750380005816635355441769867457357109716724111840179082872022755010458753852400844346833069078483304482817163293010110967708539385088243846051414656152396854779528619868215169296914241846810776173428627050624 (-6556035330318719773851/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350528942013438576300412476430195192818975470535062174628318671702408467945134022892233456498167859656336340502418507576165276279974281435317902444855206418504231354842395801384890718981869285349415836034778917279439914271326905846793283044593792 (-6542260565656208583807/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355969025960344187419813878688861436942869753627245900592580360637785101688828104655433508473048823322552566636159338471190015457920622753334089172754257647527935248160162490438870046272566099309986592192888911769545694145118433029302588409516160 (-52423063685202545755281/13562500000000000000000:ℚ) true))

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree9_packet2 : ClippedChartTree 160 16 4 :=
  .leaf (decodeClippedLeaf 16 3356734753649007550010553229962676497247621436953112906894826866358356870364766493541097397317788098303558248808120854233047305335881980968688936681865654286477061803935638185628566040378989198557661265269585689031692938474336958162918260219396353 (-26217512377019141688367/6781250000000000000000:ℚ) true)

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree10_packet2 : ClippedChartTree 160 16 4 :=
  .split 1 false packedTree8_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet2 : ClippedChartTree 160 16 4 :=
  .leaf (decodeClippedLeaf 16 3356963315471853510069912860031332407250639662830732877015801383089147410619590521050492073663509910527171343388410546897057030583703919399000842869991049462784583465111019371561836051709199459438510383023277821937109807770597633979328269073596673 (-104877190639401538993371/27125000000000000000000:ℚ) true)

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12_packet2 : ClippedChartTree 160 16 4 :=
  .split 2 false packedTree10_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree11OK_packet2⟩

private def packedTree13_packet2 : ClippedChartTree 160 16 4 :=
  .split 0 false packedTree7_packet2 packedTree12_packet2

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet2,packedTree12OK_packet2⟩

private def packedTree14_packet2 : ClippedChartTree 160 16 4 :=
  .leaf (decodeClippedLeaf 16 3345091280431150333469601367633103927250570099051108057294318277996350359341626286339631067913180834636236549174789401774670302116618215858268501707687487270199468125518517885457611954595119186920431875007267866035277544899805798759309991403667586 (-104506289246462558555697/27125000000000000000000:ℚ) true)

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree15_packet2 : ClippedChartTree 160 16 4 :=
  .split 2 true packedTree13_packet2 packedTree14_packet2

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet2,packedTree14OK_packet2⟩

private def packedTree16_packet2 : ClippedChartTree 160 16 4 :=
  .split 1 false packedTree0_packet2 packedTree15_packet2

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree15OK_packet2⟩

private def packedTree17_packet1 : ClippedChartTree 160 16 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3353623734212098953845603212105019201241076273272051990883680727285847774549015557973638743325339173148886321667580764807976043108843407925629029968940513276614363056321840803776225272635618534193708776518134780031516698820886550351326841903353986 (-26193214026683288065233/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357196748070866846857960381484522768421692562896594161028496395008488178628917304978277480758051223513483169045218167441043722998597384112062109149048440885647572845580633367973077322478904536225172894075199990594669625747285599329354902377545858 (-26221120405284561821733/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3339867620437067811423705651972374618488723046447337513035118240606505349624142161136641468040804066282355488429389723114064481175500845200315797510880519756522389843237583385305356635084288999689323707639343240590262880793040781512154995133210754 (-26085773085020485909881/6781250000000000000000:ℚ) true))

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 160 16 4 :=
  .split 0 true packedTree16_packet2 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet2,packedTree17OK_packet1⟩

private def packedTree19 : ClippedChartTree 160 16 4 :=
  .leaf (decodeClippedLeaf 16 3357307161012980126579873919360233078034166123328982451729762145606713833599490975779938137204169099011131127438042517561739810459310898957516746930851885086495110954483760916723491053035343916758360472767979484356501043088262859259880667456291075 (-13110991339698303263851/3390625000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 160 16 4 :=
  .split 1 true packedTree18_packet1 packedTree19

private theorem packedTree20OK : packedTree20.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree19OK⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree20 from rfl]
  exact packedTree20OK

private theorem numeric310Signed323BoxG13S4Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (63/20:ℚ) (253/80:ℚ) (253/173:ℚ) supportGrid310SharedP253D80N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP253D80N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed323BoxG13S4Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG13S4Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((291254637/257300000:ℚ):ℝ) ((3084356037/1286500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3522239/3100000:ℚ):ℝ) ((36981639/15500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG13S1Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG13S2Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG13S4Grouped4Support16⟩

#print axioms solution
