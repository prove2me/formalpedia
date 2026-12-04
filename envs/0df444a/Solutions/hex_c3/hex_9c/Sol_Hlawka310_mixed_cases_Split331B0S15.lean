-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B0S15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T21:19:25.877248+00:00
-- url     : https://prove2.me/submissions/26bfc342-6d3d-41bc-acaa-664624007123

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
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
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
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
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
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

/-- The `p`-norm of zero is zero. -/
@[simp]
private theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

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

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
private theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

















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


/- Derivative facts adapted from the Prove2Me submissions 4753aff4-c621-4df6-9535-63c865f87fd0
   and de577b6b-0253-45ac-9b17-ccf002bb69a6. Authors Ezzeri Esa, bwdaugherty and Yuxuan Xu.
   Distributed under Apache-2.0. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The power sum is nonneg. -/
private theorem powerSum_nonneg (p : ℝ) (v : ι → ℝ) : 0 ≤ powerSum p v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p

/-- The power sum equals the `p`-norm raised to `p`. -/
private theorem powerSum_eq_lpNorm_rpow {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v = lpNorm p v ^ p := by
  rw [lpNorm_rpow hp]
  rfl




















end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalConstruction





end HlawkaSchatten.DiagonalRealBundle

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.HessianCertificate








end HlawkaSchatten.HessianCertificate
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι]

noncomputable def signedNormPower (p x : ℝ) : ℝ := |x|^(p-2)*x






end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000


private theorem abs_signedNormPower {p : ℝ} (hp : 2<p) (x : ℝ) :
    |signedNormPower p x|=|x|^(p-1) := by
  by_cases hx : x=0
  · simp [signedNormPower,hx,Real.zero_rpow (by linarith only [hp] : p-1≠0)]
  unfold signedNormPower
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    _ = |x|^(p-2)*|x|^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add (abs_pos.mpr hx)]; congr 1 <;> ring

private theorem signedNormPower_of_nonneg {p x : ℝ} (hp : 2<p) (hx : 0≤x) :
    signedNormPower p x=x^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonneg : 0≤signedNormPower p x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx
  rwa [abs_of_nonneg nonneg,abs_of_nonneg hx] at H

private theorem signedNormPower_of_nonpos {p x : ℝ} (hp : 2<p) (hx : x≤0) :
    signedNormPower p x= -(-x)^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonpos : signedNormPower p x≤0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) hx
  rw [abs_of_nonpos nonpos,abs_of_nonpos hx] at H
  linarith only [H]








end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem signedNormPower_strictMono {p : ℝ} (hp : 2<p) :
    StrictMono (signedNormPower p) := by
  intro x y hxy
  have exponent : 0<p-1 := by linarith only [hp]
  by_cases hx : 0≤x
  · rw [signedNormPower_of_nonneg hp hx,signedNormPower_of_nonneg hp (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy exponent
  · by_cases hy : y≤0
    · rw [signedNormPower_of_nonpos hp (hxy.le.trans hy),signedNormPower_of_nonpos hp hy]
      exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hy) (neg_lt_neg hxy) exponent)
    · have hx' := lt_of_not_ge hx
      have hy' := lt_of_not_ge hy
      rw [signedNormPower_of_nonpos hp hx'.le,signedNormPower_of_nonneg hp hy'.le]
      exact (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx') _)).trans
        (Real.rpow_pos_of_pos hy' _)

noncomputable def signedColumnGap (p a s : ℝ) : ℝ :=
  |a+s|^p-|s-a|^p

private theorem signedColumnGap_strictMono {p a : ℝ} (hp : 2<p) (ha : 0<a) :
    StrictMono (signedColumnGap p a) := by
  have hp₁ : 1<p := by linarith only [hp]
  apply strictMono_of_hasDerivAt_pos (f' := fun s => p*(signedNormPower p (a+s)-signedNormPower p (s-a)))
  · intro s
    have h₁ : HasDerivAt (fun x : ℝ => |a+x|^p) (p*signedNormPower p (a+s)) s := by
      simpa only [Function.comp_def,id_eq,mul_one,signedNormPower,mul_assoc] using
        (hasDerivAt_abs_rpow (a+s) hp₁).comp s ((hasDerivAt_id s).const_add a)
    have h₂ : HasDerivAt (fun x : ℝ => |x-a|^p) (p*signedNormPower p (s-a)) s := by
      simpa only [Function.comp_def,id_eq,mul_one,signedNormPower,mul_assoc] using
        (hasDerivAt_abs_rpow (s-a) hp₁).comp s ((hasDerivAt_id s).sub_const a)
    have hEq : signedColumnGap p a = (fun x : ℝ => |a+x|^p)-(fun x : ℝ => |x-a|^p) := by
      funext x
      rfl
    rw [hEq,mul_sub]
    exact h₁.sub h₂
  · intro s
    have hx := signedNormPower_strictMono hp (show s-a<a+s by linarith only [ha])
    exact mul_pos (by linarith only [hp]) (sub_pos.mpr hx)

/-- The minority flip exchanges a strictly larger power at the total, and a bounded power at the partner. -/
private theorem signedColumnGap_swap_bounds {p a b c : ℝ} (hp : 2<p) (ha : 0<a)
    (hb : 0≤b) (hc : 0≤c) (hbc : 0<b+c) :
    let δ := signedColumnGap p (a/2) ((b+c)/2)
    let ε := signedColumnGap p (a/2) (|b-c|/2)
    0<δ ∧ 0≤ε ∧ ε≤δ := by
  have mono := signedColumnGap_strictMono hp (show 0<a/2 by positivity)
  have zero : signedColumnGap p (a/2) 0=0 := by
    simp [signedColumnGap]
  have hb' : |b-c|/2≤(b+c)/2 := by
    have H : |b-c|≤b+c := abs_le.mpr ⟨by linarith only [hb],by linarith only [hc]⟩
    linarith only [H]
  exact ⟨zero ▸ mono (show 0<(b+c)/2 by positivity),
    zero ▸ mono.monotone (show 0≤|b-c|/2 by positivity),mono.monotone hb'⟩

private theorem rpow_root_tangent {p n u : ℝ} (hp : 1<p) (hn : 0<n) (hu : 0≤n^p+u) :
    (n^p+u)^(1/p:ℝ)≤n+(1/p)*n^(1-p)*u := by
  have hP : 0<p := zero_lt_one.trans hp
  have hN := Real.rpow_pos_of_pos hn p
  have hs : -1≤u/n^p := (le_div_iff₀ hN).mpr (by linarith only [hu])
  have he : n^p+u=n^p*(1+u/n^p) := by field_simp [hN.ne']
  have hRoot : (n^p)^(1/p:ℝ)=n := by
    rw [←Real.rpow_mul hn.le]
    have c : p*(1/p)=1 := by field_simp [hP.ne']
    rw [c,Real.rpow_one]
  have hBern := rpow_one_add_le_one_add_mul_self hs (one_div_nonneg.mpr hP.le)
    ((div_le_iff₀ hP).mpr (by linarith only [hp]))
  rw [he,Real.mul_rpow hN.le (by linarith only [hs]),hRoot,Real.rpow_sub hn 1 p,Real.rpow_one]
  calc
    _ ≤ n*(1+(1/p)*(u/n^p)) := mul_le_mul_of_nonneg_left hBern hn.le
    _ = _ := by ring

/-- A minimum under a single minority sign flip supplies the receiving row's reciprocal norm cut. -/
private theorem mixed_receiver_inverse_power {p C T I J H δ ε : ℝ} (hp : 1<p) (hC : 1<C)
    (hT : 0<T) (hI : 0<I) (hJ : 0<J) (hH : 0<H) (hIT : I≤T)
    (hδ : 0<δ) (hε : 0≤ε) (hεδ : ε≤δ)
    (hI' : 0≤I^p-δ) (hH' : 0≤H^p-ε)
    (hFlip : C*(I+J+H)+T≤
      C*((I^p-δ)^(1/p:ℝ)+(J^p+ε)^(1/p:ℝ)+(H^p-ε)^(1/p:ℝ))+(T^p+δ)^(1/p:ℝ)) :
    H^(1-p)+((C-1)/C)*I^(1-p)≤J^(1-p) := by
  have cPos := zero_lt_one.trans hC
  have pPos := zero_lt_one.trans hp
  have e := rpow_root_tangent hp hI (show 0≤I^p+(-δ) by simpa only [←sub_eq_add_neg] using hI')
  rw [←sub_eq_add_neg] at e
  have f := rpow_root_tangent hp hJ (add_nonneg (Real.rpow_nonneg hJ.le _) hε)
  have g := rpow_root_tangent hp hH (show 0≤H^p+(-ε) by simpa only [←sub_eq_add_neg] using hH')
  rw [←sub_eq_add_neg] at g
  have t := rpow_root_tangent hp hT (add_nonneg (Real.rpow_nonneg hT.le _) hδ.le)
  have combined := add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add e f) g) cPos.le) t
  have drop := hFlip.trans combined
  have hChange : 0≤(1/p)*((T^(1-p)-C*I^(1-p))*δ+C*(J^(1-p)-H^(1-p))*ε) := by
    linarith only [drop]
  have hChange' : 0≤(T^(1-p)-C*I^(1-p))*δ+C*(J^(1-p)-H^(1-p))*ε :=
    nonneg_of_mul_nonneg_right hChange (one_div_pos.mpr pPos)
  have hIT' : T^(1-p)≤I^(1-p) := Real.rpow_le_rpow_of_nonpos hI hIT (by linarith only [hp])
  have lower : (C-1)*I^(1-p)*δ≤C*(J^(1-p)-H^(1-p))*ε := by
    have h := mul_le_mul_of_nonneg_right hIT' hδ.le
    linarith only [h,hChange']
  have hLeft : 0<(C-1)*I^(1-p)*δ :=
    mul_pos (mul_pos (sub_pos.mpr hC) (Real.rpow_pos_of_pos hI _)) hδ
  have hDiff : 0≤C*(J^(1-p)-H^(1-p)) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h.le hε)) (hLeft.trans_le lower)
  have e' := mul_le_mul_of_nonneg_left hεδ hDiff
  have target := le_of_mul_le_mul_right (lower.trans e') hδ
  have result : ((C-1)/C)*I^(1-p)≤J^(1-p)-H^(1-p) := by
    apply le_of_mul_le_mul_left ?_ cPos
    calc
      _ = (C-1)*I^(1-p) := by field_simp [cPos.ne']
      _ ≤ _ := target
  linarith only [result]


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000










private noncomputable def pairOrbitFlipRow (P : PairSignMatrix) (i : Fin 3) : PairSignMatrix :=
  fun j => if j=i then -P j else P j

private theorem pairOrbitFlipRow_sameAbs (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitSameAbs (pairOrbitFlipRow P i) P := by
  intro j k
  by_cases h : j=i
  · simp [pairOrbitFlipRow,h]
  · simp [pairOrbitFlipRow,h]

private theorem pairOrbitFlipRow_cost (p C : ℝ) (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitCost p C (pairOrbitFlipRow P i)-pairOrbitCost p C P =
      (C-1)*(lpNorm p (pairOrbitTotal P)-lpNorm p (pairOrbitRow P i)) := by
  have iCases : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  have total : pairOrbitTotal (pairOrbitFlipRow P i)=pairOrbitRow P i := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row0 : pairOrbitRow (pairOrbitFlipRow P i) 0=
      if i=0 then pairOrbitTotal P else if i=1 then -pairOrbitRow P 2 else -pairOrbitRow P 1 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row1 : pairOrbitRow (pairOrbitFlipRow P i) 1=
      if i=0 then -pairOrbitRow P 2 else if i=1 then pairOrbitTotal P else -pairOrbitRow P 0 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row2 : pairOrbitRow (pairOrbitFlipRow P i) 2=
      if i=0 then -pairOrbitRow P 1 else if i=1 then -pairOrbitRow P 0 else pairOrbitTotal P := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  unfold pairOrbitCost
  rw [total,row0,row1,row2]
  rcases iCases with rfl | rfl | rfl <;> norm_num [lpNorm_neg,Fin.ext_iff] <;> ring

private theorem pair_orbit_minimum_total_largest {p C : ℝ} (hC : 1<C) {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (i : Fin 3) : lpNorm p (pairOrbitRow P i)≤lpNorm p (pairOrbitTotal P) := by
  have h := sub_nonneg.mpr (minimal _ (pairOrbitFlipRow_sameAbs P i))
  rw [pairOrbitFlipRow_cost] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr hC))





end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem pairOrbit_total_eq (P : PairSignMatrix) : total (pairOrbitRow P)=pairOrbitTotal P := by
  rw [total_eq]
  ext j
  simp only [pairOrbitRow,pairOrbitTotal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring





end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos


private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb


private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le



private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le


private theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]


private theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel


private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

private theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

private theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

private theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1



end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩








end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false





private theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft










end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false



private theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

private theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩







private theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

private theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩


private theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)


private theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

private theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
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


@[simp] private theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]


@[simp] private theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]


@[simp] private theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] private theorem dot_row (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (rowForm i) (chartPoint p X)=lpNorm p (X i) := by
  rw [rowForm,dot_unit]
  fin_cases i <;> rfl

@[simp] private theorem dot_pairNorm (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (pairNormForm i) (chartPoint p X)=lpNorm p (pair X i) := by
  rw [pairNormForm,dot_unit]
  fin_cases i <;> rfl










end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private theorem smallRow310Rule.sound_of_norm_compare {p : ℝ} {X : Matrix3} (i : Fin 3)
    (h : (19/500:ℝ)*lpNorm p (pair X i)≤lpNorm p (X i)) :
    (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound := by
  simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,dot_pairNorm,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero]
  exact sub_nonpos.mpr h


private theorem receiver310Rule.sound_of_norm_compare {p : ℝ} {X : Matrix3} {a b : ℚ}
    (receiver larger minority : Fin 3)
    (h : lpNorm p (X receiver)≤(a:ℝ)*lpNorm p (X larger)+(b:ℝ)*lpNorm p (X minority)) :
    (receiver310Rule a b receiver larger minority).eval (chartPoint p X)≤
      (receiver310Rule a b receiver larger minority).bound := by
  simp only [receiver310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,Rat.cast_zero]
  linarith only [h]


private theorem smallRow310Rule.zero_lt_from_cut {p K : ℝ}
    (x y z : Fin 3 → ℝ) (hPair : y+z≠0)
    (hyMax : lpNorm p y≤lpNorm p (x+y+z)) (hzMax : lpNorm p z≤lpNorm p (x+y+z))
    (hCap : lpNorm p (x+y+z)≤(401523/500000)*(lpNorm p x+lpNorm p y+lpNorm p z))
    (hFail : hlawkaDeficit p K x y z<0)
    (cut : SmallRowCutAt p K) :
    (19/500:ℝ)*lpNorm p (y+z)<lpNorm p x := by
  by_contra! h
  exact (not_lt_of_ge (cut x y z hPair hyMax hzMax hCap h).le) hFail

private theorem smallRow310Rule.sound_of_cut {p K : ℝ} {X : Matrix3}
    (hPair : ∀ i,pair X i≠0) (hMaximum : ∀ i,lpNorm p (X i)≤lpNorm p (total X))
    (hCap : lpNorm p (total X)≤(401523/500000)*(∑ i,lpNorm p (X i)))
    (hFail : tripleDeficit p K X<0)
    (cut : SmallRowCutAt p K)
    (i : Fin 3) : (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound := by
  apply smallRow310Rule.sound_of_norm_compare
  have normCompare (x y z : Fin 3 → ℝ) (hPair : y+z≠0)
      (s : x+y+z=total X) (hY : lpNorm p y≤lpNorm p (total X)) (hZ : lpNorm p z≤lpNorm p (total X))
      (hNorm : lpNorm p x+lpNorm p y+lpNorm p z=∑ i,lpNorm p (X i))
      (hDel : hlawkaDeficit p K x y z=tripleDeficit p K X) :
      (19/500:ℝ)*lpNorm p (y+z)≤lpNorm p x :=
    (smallRow310Rule.zero_lt_from_cut x y z hPair
      (by rwa [s]) (by rwa [s]) (by rwa [s,hNorm]) (by rwa [hDel]) cut).le
  have iCases : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  rcases iCases with rfl | rfl | rfl
  · rw [pair0]
    exact normCompare (X 0) (X 1) (X 2) (by simpa only [pair0] using hPair 0)
      (total_eq X).symm (hMaximum 1) (hMaximum 2) (by rw [Fin.sum_univ_three]) rfl
  · rw [pair1]
    exact normCompare (X 1) (X 0) (X 2) (by simpa only [pair1] using hPair 1)
      (by rw [total_eq]; abel) (hMaximum 0) (hMaximum 2) (by rw [Fin.sum_univ_three]; ring)
      (by simp [tripleDeficit,hlawkaDeficit,add_comm,add_left_comm,add_assoc])
  · rw [pair2]
    exact normCompare (X 2) (X 0) (X 1) (by simpa only [pair2] using hPair 2)
      (by rw [total_eq]; abel) (hMaximum 0) (hMaximum 1) (by rw [Fin.sum_univ_three]; ring)
      (by simp [tripleDeficit,hlawkaDeficit,add_comm,add_left_comm,add_assoc])


end HlawkaSchatten.MiddlePrimal
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem inv_weighted_mean {A B x y : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hAB : A+B=1) (hx : 0<x) (hy : 0<y) :
    1/(A*x+B*y)≤A*(1/x)+B*(1/y) := by
  have hz : 0<A*x+B*y := by
    rcases lt_or_eq_of_le hA with hA' | hA'
    · exact add_pos_of_pos_of_nonneg (mul_pos hA' hx) (mul_nonneg hB hy.le)
    · have hB' : 0<B := by linarith only [hAB,hA']
      exact add_pos_of_nonneg_of_pos (mul_nonneg hA hx.le) (mul_pos hB' hy)
  have numerator : x*y≤(A*y+B*x)*(A*x+B*y) := by
    have eq : (A*y+B*x)*(A*x+B*y)=x*y*(A+B)^2+A*B*(x-y)^2 := by ring
    rw [eq,hAB]
    nlinarith only [mul_nonneg (mul_nonneg hA hB) (sq_nonneg (x-y))]
  apply (div_le_iff₀ hz).mpr
  calc
    _ = (x*y)/(x*y) := (div_self (mul_ne_zero hx.ne' hy.ne')).symm
    _ ≤ ((A*y+B*x)*(A*x+B*y))/(x*y) := div_le_div_of_nonneg_right numerator (mul_nonneg hx.le hy.le)
    _ = _ := by field_simp [hx.ne',hy.ne']

private theorem inverse_power_weighted_mean {p A B x y : ℝ}
    (hp : 2<p) (hA : 0≤A) (hB : 0≤B) (hAB : A+B=1) (hx : 0<x) (hy : 0<y) :
    (A*x+B*y)^(1-p)≤A*x^(1-p)+B*y^(1-p) := by
  have hn : 0≤p-1 := by linarith only [hp]
  have hZ : 0≤A*x+B*y := add_nonneg (mul_nonneg hA hx.le) (mul_nonneg hB hy.le)
  have h1 := Real.rpow_le_rpow (one_div_nonneg.mpr hZ) (inv_weighted_mean hA hB hAB hx hy) hn
  have h2 := (convexOn_rpow (show 1≤p-1 by linarith only [hp])).2
    (show 1/x∈ Set.Ici (0:ℝ) from one_div_nonneg.mpr hx.le)
    (show 1/y∈ Set.Ici (0:ℝ) from one_div_nonneg.mpr hy.le) hA hB hAB
  simp only [smul_eq_mul] at h2
  have pow (z : ℝ) (hz : 0≤z) : (1/z)^(p-1)=z^(1-p) := by
    rw [one_div,←Real.rpow_neg_one,←Real.rpow_mul hz]
    congr 1
    ring
  simpa only [pow _ hZ,pow _ hx.le,pow _ hy.le] using h1.trans h2

/-- Three rational anchors in this family yield the affine receiver rows used in the replay. -/
private theorem mixed_receiver_affine {p c t x y j : ℝ} (hp : 2<p) (hc : 0≤c)
    (ht : 0<t) (hx : 0<x) (hy : 0<y) (hj : 0<j)
    (hRec : x^(1-p)+c*y^(1-p)≤j^(1-p)) :
    j≤(x+c*t^p*y)/(1+c*t^(p-1))^(1+1/(p-1):ℝ) := by
  let D := 1+c*t^(p-1)
  let A := 1/D
  let B := (c*t^(p-1))/D
  let M := A*x+B*(t*y)
  have hD : 0<D := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc (Real.rpow_nonneg ht.le _))
  have hA : 0<A := one_div_pos.mpr hD
  have hB : 0≤B := div_nonneg (mul_nonneg hc (Real.rpow_nonneg ht.le _)) hD.le
  have hAB : A+B=1 := by dsimp [A,B]; rw [←add_div]; exact div_self hD.ne'
  have hM : 0<M := add_pos_of_pos_of_nonneg (mul_pos hA hx) (mul_nonneg hB (mul_nonneg ht.le hy.le))
  have hMean := inverse_power_weighted_mean hp hA.le hB hAB hx (mul_pos ht hy)
  have cut : A*x^(1-p)+B*(t*y)^(1-p)=(x^(1-p)+c*y^(1-p))/D := by
    dsimp [A,B]
    rw [Real.mul_rpow ht.le hy.le,show 1-p= -(p-1) by ring,Real.rpow_neg ht.le]
    field_simp [hD.ne',(Real.rpow_pos_of_pos ht (p-1)).ne']
  rw [cut] at hMean
  have hPow : D*M^(1-p)≤j^(1-p) := by
    rw [mul_comm D]
    exact ((le_div_iff₀ hD).mp hMean).trans hRec
  have hDivPower : (M/D^(1/(p-1):ℝ))^(1-p)=D*M^(1-p) := by
    rw [Real.div_rpow hM.le (Real.rpow_nonneg hD.le _),←Real.rpow_mul hD.le]
    have exp : (1/(p-1:ℝ))*(1-p)= -1 := by
      field_simp [show p-1≠0 by linarith only [hp]]
      ring
    rw [exp,Real.rpow_neg_one]
    field_simp [hD.ne']
  have result := (Real.rpow_le_rpow_iff_of_neg
    (div_pos hM (Real.rpow_pos_of_pos hD _)) hj (show 1-p<0 by linarith only [hp])).mp
      (hDivPower.trans_le hPow)
  have mean : M=(x+c*t^p*y)/D := by
    have hT : t^(p-1)*t=t^p := by
      rw [←Real.rpow_add_one ht.ne']
      congr 1
      ring
    dsimp [M,A,B]
    field_simp [hD.ne']
    linear_combination c*y*hT
  have denominator : M/D^(1/(p-1):ℝ)=(x+c*t^p*y)/D^(1+1/(p-1):ℝ) := by
    rw [mean,Real.rpow_add hD,Real.rpow_one,div_div]
  rwa [denominator] at result


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 3000000

private noncomputable def flipMinorityEntry (P : PairSignMatrix) (d : Fin 3) : PairSignMatrix :=
  fun i j => if i=0 ∧ j=d then -P i j else P i j

private theorem flipMinorityEntry_sameAbs (P : PairSignMatrix) (d : Fin 3) :
    pairOrbitSameAbs (flipMinorityEntry P d) P := by
  intro i j
  by_cases h : i=0 ∧ j=d <;> simp [flipMinorityEntry,h]

private theorem powerSum_oneColumn {p : ℝ} {u v : Fin 3 → ℝ} (d : Fin 3)
    (hRest : ∀ j, j≠d → u j=v j) :
    powerSum p u=powerSum p v+(|u d|^p-|v d|^p) := by
  let indices : Finset (Fin 3) := Finset.univ.erase d
  have sumSame : (∑ j ∈ indices,|u j|^p)=(∑ j ∈ indices,|v j|^p) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hRest j (Finset.mem_erase.mp hj).1]
  have first := Finset.sum_erase_add Finset.univ (fun j => |u j|^p) (Finset.mem_univ d)
  have second := Finset.sum_erase_add Finset.univ (fun j => |v j|^p) (Finset.mem_univ d)
  change (∑ j ∈ indices, |u j|^p)+|u d|^p=powerSum p u at first
  change (∑ j ∈ indices, |v j|^p)+|v d|^p=powerSum p v at second
  linarith only [first,second,sumSame]

private theorem norm_eq_of_powerSum_change {p : ℝ} (hp : 0<p) {u v : Fin 3 → ℝ} {d : ℝ}
    (h : powerSum p u=powerSum p v+d) : lpNorm p u=(lpNorm p v^p+d)^(1/p:ℝ) := by
  have he := congrArg (fun z : ℝ => z^(1/p:ℝ)) h
  simp only [powerSum_eq_lpNorm_rpow hp] at he
  rw [←Real.rpow_mul (lpNorm_nonneg p u),show p*(1/p)=1 by field_simp [hp.ne'],Real.rpow_one] at he
  exact he

/-- At an orbit minimum, an actual mixed column gives the receiver inequality for its smaller partner. -/
private theorem mixed_column_receiver_at_zero {p C a b c : ℝ} (hp : 2<p) (hC : 1<C)
    (P : PairSignMatrix) (d : Fin 3) (h₀ : P 0 d= -a) (h₁ : P 1 d=b) (h₂ : P 2 d=c)
    (ha : 0<a) (hb : 0≤b) (hbc : b≤c) (hActive : 0<b+c)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q) :
    lpNorm p (pairOrbitRow P 2)^(1-p)+((C-1)/C)*lpNorm p (pairOrbitRow P 0)^(1-p)≤
      lpNorm p (pairOrbitRow P 1)^(1-p) := by
  let Q := flipMinorityEntry P d
  let δ := signedColumnGap p (a/2) ((b+c)/2)
  let ε := signedColumnGap p (a/2) ((c-b)/2)
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1<p := by linarith only [hp]
  have gaps : 0<δ ∧ 0≤ε ∧ ε≤δ := by
    have h := signedColumnGap_swap_bounds hp ha hb (hb.trans hbc) hActive
    have he : |b-c|=c-b := by rw [abs_of_nonpos (sub_nonpos.mpr hbc)]; ring
    simpa only [δ,ε,he] using h
  have restT (j : Fin 3) (hj : j≠d) : pairOrbitTotal Q j=pairOrbitTotal P j := by
    simp [Q,flipMinorityEntry,pairOrbitTotal,hj,smul_eq_mul]
  have restR (i j : Fin 3) (hj : j≠d) : pairOrbitRow Q i j=pairOrbitRow P i j := by
    simp [pairOrbitRow,restT j hj,Q,flipMinorityEntry,hj]
  have totalQ : pairOrbitTotal Q d=(a+b+c)/2 := by
    simp [Q,flipMinorityEntry,pairOrbitTotal,smul_eq_mul,h₀,h₁,h₂]
    ring
  have totalP : pairOrbitTotal P d=(-a+b+c)/2 := by
    simp [pairOrbitTotal,smul_eq_mul,h₀,h₁,h₂]
    ring
  have hT : powerSum p (pairOrbitTotal Q)=powerSum p (pairOrbitTotal P)+δ := by
    rw [powerSum_oneColumn d restT,totalQ,totalP]
    unfold δ signedColumnGap
    rw [show (a+b+c)/2=a/2+(b+c)/2 by ring,show (-a+b+c)/2=(b+c)/2-a/2 by ring]
  have change0 : powerSum p (pairOrbitRow Q 0)=powerSum p (pairOrbitRow P 0)+(-δ) := by
    rw [powerSum_oneColumn d (restR 0)]
    have q0 : Q 0 d=a := by simp [Q,flipMinorityEntry,h₀]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q0,h₀,δ,signedColumnGap]
    have eq₁ : (a+b+c)/2-a=(b+c)/2-a/2 := by ring
    have eq₂ : (-a+b+c)/2-(-a)=a/2+(b+c)/2 := by ring
    rw [eq₁,eq₂]
    ring
  have change1 : powerSum p (pairOrbitRow Q 1)=powerSum p (pairOrbitRow P 1)+ε := by
    rw [powerSum_oneColumn d (restR 1)]
    have q1 : Q 1 d=b := by simp [Q,flipMinorityEntry,h₁]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q1,h₁,ε,signedColumnGap]
    have eq₁ : (a+b+c)/2-b=a/2+(c-b)/2 := by ring
    have eq₂ : (-a+b+c)/2-b=(c-b)/2-a/2 := by ring
    rw [eq₁,eq₂]
  have change2 : powerSum p (pairOrbitRow Q 2)=powerSum p (pairOrbitRow P 2)+(-ε) := by
    rw [powerSum_oneColumn d (restR 2)]
    have q2 : Q 2 d=c := by simp [Q,flipMinorityEntry,h₂]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q2,h₂,ε,signedColumnGap]
    have eq₁ : (a+b+c)/2-c= -((c-b)/2-a/2) := by ring
    have eq₂ : (-a+b+c)/2-c= -(a/2+(c-b)/2) := by ring
    rw [eq₁,eq₂,abs_neg,abs_neg]
    ring
  have firstNonneg : 0≤lpNorm p (pairOrbitRow P 0)^p-δ := by
    rw [←powerSum_eq_lpNorm_rpow hp₀,sub_eq_add_neg,←change0]
    exact powerSum_nonneg _ _
  have lastNonneg : 0≤lpNorm p (pairOrbitRow P 2)^p-ε := by
    rw [←powerSum_eq_lpNorm_rpow hp₀,sub_eq_add_neg,←change2]
    exact powerSum_nonneg _ _
  have hCost := minimal Q (flipMinorityEntry_sameAbs P d)
  unfold pairOrbitCost at hCost
  rw [norm_eq_of_powerSum_change hp₀ hT,norm_eq_of_powerSum_change hp₀ change0,
    norm_eq_of_powerSum_change hp₀ change1,norm_eq_of_powerSum_change hp₀ change2,
    ←sub_eq_add_neg,←sub_eq_add_neg] at hCost
  exact mixed_receiver_inverse_power hp₁ hC hTotal (hRows 0) (hRows 1) (hRows 2)
    (pair_orbit_minimum_total_largest hC minimal 0) gaps.1 gaps.2.1 gaps.2.2
    firstNonneg lastNonneg hCost


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2800000

private theorem three_sum_perm {α : Type*} [AddCommMonoid α] (e : Equiv.Perm (Fin 3))
    (u : Fin 3 → α) : u (e 0)+u (e 1)+u (e 2)=u 0+u 1+u 2 := by
  simpa only [Fin.sum_univ_three] using Equiv.sum_comp e u

private theorem pairOrbitTotal_perm (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) :
    pairOrbitTotal (P ∘ e)=pairOrbitTotal P := by
  unfold pairOrbitTotal
  exact congrArg (fun x : Fin 3 → ℝ => (1/2:ℝ) • x) (three_sum_perm e P)

private theorem pairOrbitRow_perm (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    pairOrbitRow (P ∘ e) i=pairOrbitRow P (e i) := by
  simp only [pairOrbitRow,pairOrbitTotal_perm,Function.comp_apply]

private theorem pairOrbitCost_perm (p C : ℝ) (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) :
    pairOrbitCost p C (P ∘ e)=pairOrbitCost p C P := by
  simp only [pairOrbitCost,pairOrbitRow_perm,pairOrbitTotal_perm]
  rw [three_sum_perm e (fun i => lpNorm p (pairOrbitRow P i))]

private theorem pairOrbitMin_perm {p C : ℝ} {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (e : Equiv.Perm (Fin 3)) :
    ∀ Q, pairOrbitSameAbs Q (P ∘ e) → pairOrbitCost p C (P ∘ e)≤pairOrbitCost p C Q := by
  intro Q h
  have before : pairOrbitSameAbs (Q ∘ e.symm) P := by
    intro i j
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (e.symm i) j
  simpa only [pairOrbitCost_perm] using minimal (Q ∘ e.symm) before

private noncomputable def columnReflect (d : Fin 3) (σ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => if j=d then σ*v j else v j

private theorem columnReflect_abs (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (v : Fin 3 → ℝ) (i : Fin 3) : |columnReflect d σ v i|=|v i| := by
  by_cases h : i=d <;> simp [columnReflect,h,abs_mul,hσ]

private theorem columnReflect_norm (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (p : ℝ) (v : Fin 3 → ℝ) : lpNorm p (columnReflect d σ v)=lpNorm p v := by
  unfold lpNorm
  simp only [Real.norm_eq_abs,columnReflect_abs d hσ]

private theorem pairOrbitTotal_reflect (P : PairSignMatrix) (d : Fin 3) (σ : ℝ) :
    pairOrbitTotal (fun i => columnReflect d σ (P i))=columnReflect d σ (pairOrbitTotal P) := by
  ext j
  by_cases h : j=d <;> simp [pairOrbitTotal,columnReflect,h,smul_eq_mul] <;> ring

private theorem pairOrbitRow_reflect (P : PairSignMatrix) (d : Fin 3) (σ : ℝ) (i : Fin 3) :
    pairOrbitRow (fun j => columnReflect d σ (P j)) i=columnReflect d σ (pairOrbitRow P i) := by
  ext j
  rw [pairOrbitRow]
  change (pairOrbitTotal (fun i => columnReflect d σ (P i))) j-columnReflect d σ (P i) j=
    columnReflect d σ (pairOrbitRow P i) j
  rw [pairOrbitTotal_reflect]
  by_cases h : j=d <;> simp [pairOrbitRow,columnReflect,h] <;> ring

private theorem pairOrbitCost_reflect (P : PairSignMatrix) (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (p C : ℝ) : pairOrbitCost p C (fun i => columnReflect d σ (P i))=pairOrbitCost p C P := by
  simp only [pairOrbitCost,pairOrbitRow_reflect,pairOrbitTotal_reflect,columnReflect_norm d hσ]

private theorem pairOrbitMin_reflect {p C : ℝ} {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (d : Fin 3) {σ : ℝ} (hσ : |σ|=1) :
    ∀ Q, pairOrbitSameAbs Q (fun i => columnReflect d σ (P i)) →
      pairOrbitCost p C (fun i => columnReflect d σ (P i))≤pairOrbitCost p C Q := by
  intro Q h
  have h' : pairOrbitSameAbs Q P := by
    intro i j
    exact (h i j).trans (columnReflect_abs d hσ _ j)
  simpa only [pairOrbitCost_reflect P d hσ] using minimal Q h'

/-- The receiver comparison for row labels and orientation explicitly supplied by a signed chart. -/
private theorem mixed_column_receiver {p C a b c σ : ℝ} (hp : 2<p) (hC : 1<C)
    (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (d : Fin 3) (hσ : |σ|=1)
    (h₀ : σ*P (e 0) d= -a) (h₁ : σ*P (e 1) d=b) (h₂ : σ*P (e 2) d=c)
    (ha : 0<a) (hb : 0≤b) (hbc : b≤c) (hActive : 0<b+c)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q) :
    lpNorm p (pairOrbitRow P (e 2))^(1-p)+((C-1)/C)*lpNorm p (pairOrbitRow P (e 0))^(1-p)≤
      lpNorm p (pairOrbitRow P (e 1))^(1-p) := by
  let Q : PairSignMatrix := P ∘ e
  let R : PairSignMatrix := fun i => columnReflect d σ (Q i)
  have hMinR := pairOrbitMin_reflect (pairOrbitMin_perm minimal e) d hσ
  have hTotalR : lpNorm p (pairOrbitTotal R)=lpNorm p (pairOrbitTotal P) := by
    simp only [R,pairOrbitTotal_reflect,columnReflect_norm d hσ,Q,pairOrbitTotal_perm]
  have hRowsR (i : Fin 3) : lpNorm p (pairOrbitRow R i)=lpNorm p (pairOrbitRow P (e i)) := by
    simp only [R,pairOrbitRow_reflect,columnReflect_norm d hσ,Q,pairOrbitRow_perm]
  have H := mixed_column_receiver_at_zero hp hC R d
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₀)
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₁)
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₂)
    ha hb hbc hActive (by rwa [hTotalR]) (fun i => by rw [hRowsR]; exact hRows _) hMinR
  simpa only [hRowsR] using H


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem receiver_coefficient_mono {k K : ℝ} (hk : 1<k) (hK : k≤K) :
    (2*k-2)/(2*k-1)≤(2*K-2)/(2*K-1) := by
  have hk' : 0<2*k-1 := by linarith only [hk]
  have hKK : 0<2*K-1 := by linarith only [hk,hK]
  have eq (x : ℝ) (hx : 2*x-1≠0) : (2*x-2)/(2*x-1)=1-1/(2*x-1) := by
    field_simp [hx]
    ring
  rw [eq k hk'.ne',eq K hKK.ne']
  exact sub_le_sub_left (one_div_le_one_div_of_le hk' (by linarith only [hK])) 1

private def ReceiverSlopeBounds (p c t a b : ℝ) : Prop :=
  1/(1+c*t^(p-1))^(1+1/(p-1):ℝ) ≤ a ∧
  c*t^p/(1+c*t^(p-1))^(1+1/(p-1):ℝ) ≤ b

/-- Rational outward slope bounds transport the strict mixed receiver to one linear comparison. -/
private theorem mixed_receiver_affine_rounded {p c C t a b x y j : ℝ} (hp : 2<p)
    (hc : 0≤c) (hc' : c≤(C-1)/C) (ht : 0<t) (hx : 0<x) (hy : 0<y) (hj : 0<j)
    (hRec : x^(1-p)+((C-1)/C)*y^(1-p)≤j^(1-p)) (hSlopes : ReceiverSlopeBounds p c t a b) :
    j≤a*x+b*y := by
  have hRec' : x^(1-p)+c*y^(1-p)≤j^(1-p) :=
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hy.le _))).trans hRec
  have h := mixed_receiver_affine hp hc ht hx hy hj hRec'
  let D := (1+c*t^(p-1))^(1+1/(p-1):ℝ)
  have split : (x+c*t^p*y)/D=(1/D)*x+(c*t^p/D)*y := by
    rw [add_div]
    ring
  change j≤(x+c*t^p*y)/D at h
  rw [split] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hSlopes.1 hx.le)
    (mul_le_mul_of_nonneg_right hSlopes.2 hy.le))


end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

/-- The receiver rows are valid at the true orbit coefficient and a weaker certified anchor. -/
private theorem receiver310Rule.sound_of_mixed_orbit {p k k₀ c t σ u v w : ℝ} {a b : ℚ}
    (hp : 2<p) (hk₀ : 1<k₀) (hk : k₀≤k) (ht : 0<t)
    (hc : 0≤c) (hcAnchor : c≤(2*k₀-2)/(2*k₀-1))
    (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (d : Fin 3) (hσ : |σ|=1)
    (h₀ : σ*P (e 0) d= -u) (h₁ : σ*P (e 1) d=v) (h₂ : σ*P (e 2) d=w)
    (hu : 0<u) (hv : 0≤v) (hvw : v≤w) (hActive : 0<v+w)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p (2*k-1) P≤pairOrbitCost p (2*k-1) Q)
    (slope : ReceiverSlopeBounds p c t a b) :
    (receiver310Rule a b (e 1) (e 2) (e 0)).eval (chartPoint p (pairOrbitRow P))≤
      (receiver310Rule a b (e 1) (e 2) (e 0)).bound := by
  have hC : 1<2*k-1 := by linarith only [hk₀,hk]
  have hRec := mixed_column_receiver hp hC P e d hσ h₀ h₁ h₂ hu hv hvw hActive
    hTotal hRows minimal
  have hCoeff : (2*k₀-2)/(2*k₀-1)≤((2*k-1)-1)/(2*k-1) := by
    convert receiver_coefficient_mono hk₀ hk using 1 <;> ring
  exact receiver310Rule.sound_of_norm_compare _ _ _
    (mixed_receiver_affine_rounded hp hc (hcAnchor.trans hCoeff) ht (hRows (e 2)) (hRows (e 0))
      (hRows (e 1)) hRec slope)

/-- Ordering the two majority entries is one exact linear row in the chart replay. -/
private theorem pairOrbit_diff_eq_rows (P : PairSignMatrix) (i j d : Fin 3) :
    P i d-P j d=pairOrbitRow P j d-pairOrbitRow P i d := by
  simp only [pairOrbitRow,Pi.sub_apply]
  ring

private theorem receiver310Order_sound {p σ : ℝ} (P : PairSignMatrix) (i j d : Fin 3)
    (h : σ*P i d≤σ*P j d) (s : ℚ) (hs : (s:ℝ)=σ) :
    (asRow ((fun k => s*coordForm j d k)-(fun k => s*coordForm i d k))).eval
      (chartPoint p (pairOrbitRow P))≤
        (asRow ((fun k => s*coordForm j d k)-(fun k => s*coordForm i d k))).bound := by
  simp only [asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,Rat.cast_zero,hs]
  have eq := pairOrbit_diff_eq_rows P i j d
  have hdiff : σ*(P i d-P j d)≤0 := by linarith only [h, mul_sub σ (P i d) (P j d)]
  rw [eq,mul_sub] at hdiff
  exact hdiff


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem orbit_chart_cut_facts {p K : ℝ} {θ : ChartParameters}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (P : PairSignMatrix) (chart : ChartFacts θ p (pairOrbitRow P) o s)
    (hk : 1<(θ.k:ℝ)) (hd : 0<(θ.d:ℝ)) (hA : (θ.A:ℝ)≤3*(401523/500000))
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K) :
    (∀ i,0<signedPair (pairOrbitRow P) s i (o i 0)) ∧
    0<lpNorm p (pairOrbitTotal P) ∧ (∀ i,0<lpNorm p (pairOrbitRow P i)) ∧
    ∀ i,(smallRow310Rule i).eval (chartPoint p (pairOrbitRow P))≤(smallRow310Rule i).bound := by
  let X := pairOrbitRow P
  have hp := zero_lt_one.trans_le chart.pOne
  have hBelow : (θ.A:ℝ)<3 := hA.trans_lt (by norm_num)
  have hPairNorm (i : Fin 3) : 0<lpNorm p (pair X i) :=
    raw_pair_positive chart.pOne hk hBelow X chart.chart.raw i
  have hPair (i : Fin 3) : pair X i≠0 := by
    intro zero
    have H := hPairNorm i
    rw [zero,lpNorm_zero hp] at H
    exact (lt_irrefl 0) H
  have hCap : lpNorm p (total X)≤(401523/500000)*(∑ i,lpNorm p (X i)) := by
    rw [chart.chart.raw.sum]
    exact chart.chart.raw.total_cap.trans (by linarith only [hA])
  have small := smallRow310Rule.sound_of_cut hPair chart.chart.raw.row_total hCap failure cut
  refine ⟨fun i => (mul_pos hd (hPairNorm i)).trans_le (chart.chart.main i),?_,?_,small⟩
  · rw [←pairOrbit_total_eq]
    exact zero_lt_one.trans_le chart.chart.raw.total_one
  · intro i
    have H := small i
    simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,dot_pairNorm,
      Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero] at H
    exact (mul_pos (by norm_num : (0:ℝ)<19/500) (hPairNorm i)).trans_le (sub_nonpos.mp H)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem receiver310Coefficient30 (K : ℝ) (hk : (1835873729/1584100000 : ℝ)≤K) :
    (0:ℝ)≤(57503/250000 : ℝ) ∧ (57503/250000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (57503/250000 : ℝ)≤(2*(1835873729/1584100000 : ℝ)-2)/(2*(1835873729/1584100000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell30Anchor0 (p : ℝ) (hp : (⟨(511/160:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (57503/250000 : ℝ) (3/4 : ℝ) (4228341/5000000 : ℝ) (388059/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (57503/250000 : ℝ)
  have h2 : (⟨(57503/250000:ℚ), (57503/250000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57503/250000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(351/160:ℚ), (11/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(5/11:ℚ), (160/351:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(16/11:ℚ), (511/351:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(663811531379/1250000000000:ℚ), (106400983481/200000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5310492251032,5320049174050)) (right:=powerIntervalFromScaled (3/4:ℚ) (5310492251032,5320049174050)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(305369235911/2500000000000:ℚ), (611837575311/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(2805369235911/2500000000000:ℚ), (5611837575311/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(11824969554177/10000000000000:ℚ), (11830107466173/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2805369235911/2500000000000:ℚ) (11824969554177,11826734464321)) (right:=powerIntervalFromScaled (5611837575311/5000000000000:ℚ) (11828339052337,11830107466173)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(8453008587279/10000000000000:ℚ), (1691336278573/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1991434594137/5000000000000:ℚ), (1995018440269/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (3982869188274,3990036880538)) (right:=powerIntervalFromScaled (3/4:ℚ) (3982869188274,3990036880538)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(916107707733/10000000000000:ℚ), (917756362967/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(387193316017/5000000000000:ℚ), (776117315789/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(1691336278573/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(776117315789/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell30Anchor1 (p : ℝ) (hp : (⟨(511/160:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (57503/250000 : ℝ) (1 : ℝ) (924981/1250000 : ℝ) (851027/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (57503/250000 : ℝ)
  have h2 : (⟨(57503/250000:ℚ), (57503/250000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57503/250000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(351/160:ℚ), (11/5:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(5/11:ℚ), (160/351:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(16/11:ℚ), (511/351:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2300119999999/10000000000000:ℚ), (2300120000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12300119999999/10000000000000:ℚ), (12300120000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(6756896061831/5000000000000:ℚ), (675870780319/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12300119999999/10000000000000:ℚ) (13513792123662,13517415606377)) (right:=powerIntervalFromScaled (12300120000001/10000000000000:ℚ) (13513792123665,13517415606380)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(295914553231/400000000000:ℚ), (7399847436229/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2300119999999/10000000000000:ℚ), (2300120000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(1701597455443/10000000000000:ℚ), (1702053708503/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(7399847436229/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(1702053708503/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell30Anchor2 (p : ℝ) (hp : (⟨(511/160:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (57503/250000 : ℝ) (4/3 : ℝ) (5929523/10000000 : ℝ) (3424319/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (57503/250000 : ℝ)
  have h2 : (⟨(57503/250000:ℚ), (57503/250000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57503/250000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(351/160:ℚ), (11/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(5/11:ℚ), (160/351:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(16/11:ℚ), (511/351:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(3759363747531/2000000000000:ℚ), (18830646063091/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18796818737655,18830646063091)) (right:=powerIntervalFromScaled (4/3:ℚ) (18796818737655,18830646063091)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(864698774297/2000000000000:ℚ), (541409320283/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(2864698774297/2000000000000:ℚ), (1791409320283/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(16864765818479/10000000000000:ℚ), (16885960085291/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2864698774297/2000000000000:ℚ) (16864765818479,16872615068255)) (right:=powerIntervalFromScaled (1791409320283/1250000000000:ℚ) (16878092757484,16885960085291)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(740259951869/1250000000000:ℚ), (5929522003231/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1253121249177/500000000000:ℚ), (25107528084121/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (25062424983540,25107528084121)) (right:=powerIntervalFromScaled (4/3:ℚ) (25062424983540,25107528084121)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2882329247657/5000000000000:ℚ), (1155006549937/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(1706938328113/5000000000000:ℚ), (428039796983/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(5929522003231/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(428039796983/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


end HlawkaSchatten.DiagonalConstruction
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

private def supportWords : Array ℕ := #[393151795619971896912763340197811888725425297556311355572031617151074061660835822183750405688855792008614139869301201612377047456385239680702783857634408139953443861046870024706089411320981875015147911715955715083918638670930434153049778424783542307686768715736353413688320087384000734384534135509416782580285681918060795875992457163286606804584028210368877369357829220073622246302430540126801081141235474360416316,
  967737966951367631899256761400207007935833659007826038752610179238611556719872267602527252434117570208565161094339731891454772747484507036395108549215093717209670706260379316654647577015642629700140214549710052172085547848442005884489057693886829466080684625557646796493243015175464432564653132177713452935304470906599984185613351497933669048527788472796435462396256470093538871455383121724012021568378464562914891,
  859961141998488816810188183926358052257381005444304547611308727738650524513766005713267194230635061743738116663290727159675197958157782683224306871979347905666992626999555330774404201637353666774786715282284247571241299893269054585005698404106080223778729380702529809596333087375611864637291811455197150831321305297472750117178695328996306564365811897602770367852978305112202497971898886547942134348152630872622755,
  388237826892998346243175320994322354970308155282162847799886260604798026304059470023743205706830703726393631153471057329725209751797209127994028346317133455344961187630732021084521988551587491880026303899832151935845704439842156434936254657744742812679446074411452481120184989539933740954003889159036992746320333216883102040482330048833793557584900557219695139114414886779663555080848556805376163917188443621911926,
  424305192983746337780633412464998657785313490084770096732522901372081134320457296013838225282400128667770009851483221093106695659894297402231300472219372643198715241172424828760240760489254238975061313234883662142762810397712951240326074628541059078086933118121477577501692724767442948018674004225558886827597374256871906854017613535471331944626760031827792728617652793875968045194786594931556259165303484162569228,
  942085883846406540737907699798711896166247253044499147088777782974563027454949249741357570355752357251517199800378469422716252300020012942646411695327027243434617090968127979207512949867939412552505407053498972264027112785309719865530723600381886223617706042216865062445294892673001165779333774171221861870386104605348582336841020364267992269490636700134678096714163744217012021587307231281206934404595948612958312,
  1001077743763846704185379152997467030689527055124687596558390322791580172774270061076808377704557875931455728338583209485569546853758162611893136937094802721673914932316316981210997820607170850696030332121667601794159951260361672323822015916016843886815960738898085570248308320512462044468718803537826786524283756695021849975134619783217842572953622607270718273908123280362023189590354058471731406925753264493119666,
  1022785352860019664396773170055346143451992225714992183094232737991980694023864686991351214967031515315001769767924827185989185859117847067438514165099518011793676593907081968331657988312027040553438542023994401618380919850680167285670834348923926370067838432286220780342201320096551407380690164457855895326070899961724461840388942035337217417502013001289845329673562371857728881001080112742652538545261432174633147,
  849633452686578597496096806059525141210136386755409559439340287028115057829256708873302121463245009148121424074272521822162889160192243143612056257780268874367897939850828636038351148406994537887913899270317939895178539143102708515402486618315644708501565793048801185108163362736717836391420315279733222793687747942119257331107224383033502414928129355852060779658448940977706446496637223860831742035385746427294079,
  930714161133267822871123120428654415209242823546240379282683566112721972860145964869320837908838660708589246897453822530750356752967500820931192517041310936411040373023188868246798901472448803431801569350786961797569579137786655894544359467809176148380841147613482559952230863267801766648954169178898269055651332580800388242625957113433775553529948205734694948937614814064064173735516808982366707386217147226165750,
  543236836987195809929024654233537284135078494886869021486619504212837072544549113668112147756854537379070808125674685508524309106110055522370397874905141613610320471441498980135663337734205153166903347645869778661396012183905771436092458715006758163631368638112397774490286621233216057931192961205418521475046101248992954507962056850727246562989647853787666311016171313822084267983876856258119334101932812845479484,
  525216922292692041380997000177219876434090975016044013139143910689559796816188204347131771529565762337320826986250763653120338972509075829042442580175777558744546834321233919310424303721232278643938641988622111990970915275019954009441082605462358331190911716739108856023345027658204646241155462336288635076114907823655434271846024965629837246293041593681318883182692699049904561291382962490505871118743045712418263,
  660901213169727367426167568072642099543845091776121278297569924297029204124210904572815484852104910446676486354256295466552654059669329775102243378642078951470527186527566043492596199375935945823667379165906167908979832426620161302348118345171658009238139289524884813618372892802994125865102763184394767839555441021131366698774594495904336396246746166299375901865195535167319912439212474470592897498680380380562187,
  665455262756424359992117060500142451067470308486262817566708976292899778877209670725033811234368824858722295355991377687497155945710139928325474470989166928773293585964561272129444195093802155501902279322929696380595630504607459555677840389840777686228780977528216566481293721438448152975363794875697331466452418915261428390111168509757854759322220745388059431776028647984240835665183079126154685577591028700900261,
  619691669753138053238316127262162884631032116735271187417638901715487104605634736622748872449618028750149520439429740879733944688415713051057011343741228857451104465863220790675925138043937183763300912466131413311756043380088298333690304411491627052833241625872865000502863842794295556261896736161810165379066009018217920112694091802768545285555225109577283743023019498414132759038197905704874992246448205297381690,
  1147275464141588880099845614032315050876782342502856293922393102191785726284370672624390894862798052836567763634937324867445513228139500994094472723348212147787035941190314813655455840538713828243689920305453850909774629325675672651311504101510781811009849392680055915561216575182190653261477826789038145124142871291161219385951087420161303801912786570936999351059831400569980531329539793112165355926850248161839044,
  613914423108116036762736006641650451045652709925690960234880882465917426196277024043906284816416077507640328819543479402146772611872564660853068770453696241423728431181040917548768785580420250931743485943766850737332145392321180604338318394712309525628240599397621241355379037493922842082958289984362358745933123438480745851541095054896187939411514663949213599568640580795262675255220156023154007654762382923520822,
  623845949887286305361622279362047051886219436536795679163769656009588234385977011872986990978401113726255240404190953347047902284652542900913549203976813111281230137901802440254172208172364720095129469320164081146412103592753137376299076206918457384952963785693671522968365154913127563804769649855844699295000938832967176609226988124834230019464072833497382966951390687649238509337866106550118411647751665954536138,
  1094617289783832689853766061426188404854422353425900655877021659044132416068384297387364990881813486679215890038403441730255109041543578446290084827948757086179391234880059581403680473527459761195925692570390745987145040766615815343074942435843589255248116328559264348102272486542638886684839931905567142750281606523035526584456634105351101776316325848744586178204096177011210849375567431330004672786973868583971994,
  651589486982651268632519179301242757752204624723288937485994013967997806457210325870534906294630785700662290910650121038846446548426358645633963030319999279215362603500110523548067393396185048612391502506729367716481297392191409070694494661595262318457018495333640250836468924441020619343876700715176804178065743928960147130558963757877833088113515042229924761428779128392637054321173217029303783982933863986228700,
  926719053425679569226619848440877707589290321686376323792943545270712770548007325607106158203555537938695855334274657531449700725261392174791809729915267374104369583925039045028209569530203924748871012175958397982504982314929302528289104841944422090698127320806617141425067549713917857069001686469018286016045140497649487718784348443951439505838876553081456420929823155808665717279419769063388379527219468191783938,
  975524444101419351746770621132461624792929914514246738592670560705649740664641944050644590318602691295447551136528469948457824049093388010730033121089489799057708406902568833203807311150496443539225794317326050587122178714665552189145160797240114073101914362806599597240424738640273741422871375215928190291279956819759686224613953743808654416609812407618582306433339946443295611336570792226013956856159094523028660,
  675255577702085559382366446506592049846388752110926990222124716327575386278660268742386658408806031242838171294015763668661839078235904355864259037376733747558178199679653031858682771093965031442704440291053337256977842098198718282333519170989020303443071221494458206920937717217072394054575998018555772856231692899817424471074830707937377207616946014376601566061700878958636609563354490893311156474962458618553648,
  1201816608679743627571172405274719360959009374708236918568795504636590013761569239470164960976874581060589669793983456167708220177722127642454071155288095322662175381832394494788213393760827056584180799168541169757768205437278274324321732161803000361227960245470824750232860463904032302965504272911995706006633062768237287918094806518268617717285870617750442932956782448752535334154765624392599373807114550539626665,
  614809236319059788776679974757655779484234631528962485791463684038128567933431615213389298998381792814856983391524976722046458788615725101895834910447150638390718070032880646679975726181831861622211572409100703678187358233776872905458697052282517447862774409309286842953207818071919799002893087245640888366009927529074007522523446247253184202566157661782344307045700047913944974753204039243778478622811010170886027,
  868896379506278793304483561305998787184899595216626835114689817470483578871353832131328557077067930738616336446668850308075188975058100511474716904938406607428524826144030495148080558085122875514848872160864920707037579594546064432932657384348913691742538253198589783947692960886337220187608152885701208584739549218693151026581489843928811029954725697634003184205222175063849627190306939972270163419739534532759694,
  939815341442316064777680642690785828746147269051409349649802595572568096127545246898272873459022529520721882147250834778134810796662936733881956097501619454984257419550948295077241154379187867946916699365565467022494368745713336814804787264340589747171811918587064648897203324618745996030493010385056144043663637314559240333691051299795044396045395393433729361727926320762815376023571791188814438929867157655076411,
  1063159044415119922603395983852953464953856820092333489693825679339149631734860729105233253736372322525593042343637592723539303073960300301786397097904665475068075904851095928272981463443124117070762821920544564469154914882377011314429899031374711280875553853498451770759834008166722160670075094455905107590653905137773326826746410462520486896026884819270509385172081214021687164462573214582331298310407389403395319,
  626921834783736071656135343011045258145902860197560774382557126934620495698394535234916622902289301009140982886061972927739927136014294719131124205495111113157517349849326578970632874326090104735462413718944398959459128816286632578909949040289964912649510557550725777715044209053863041542593643434810515992624486230146026894306900704816047626458434270647844072553083348657425590162434026172116567601027132265487343,
  918810456405489290756303809302458819226533230873368329821892198971846378817256487074503175617277478224714923834136641697691119732097599828341677847359632753761283080991446999187388992197101152752685703023261185407539642536640938462499551122451428692955909996313124146539733295447816070088034108812933769410264022963851801406928281798210238860623577839679728513803423803569904424893217281040155479848346845478117797,
  760719894422345458795176183940474880173108233907760399170712959546141252095368096656826091228658589038895592130508592252010022380230739114321067101427278287824748795017027700520208523202566257952650180701707693044937764672144598494846368045137058328106099664344191181685219008242680170611860335343854749106433791804266126623791079783847499955366424478796550853230492626485100877405784012297148753596058373858562628,
  613649246366319329641645003884298731113418988957004538754126448223249675584955103660403278008387095323386711231425109977383819266836275346061437068254932774166561039576758022483152434353185585051780053865585462627233651845694117893161747913814633733613107244147636119968285055525544877502477811493561818857273013194987780103264413181144568749832296684231760688176093401710959489690018239300837952645365187649785135,
  747531124399014114777657593753725013789169501666411420263243143534889625345266462324136359681453548802746493380601292536286830687023665787671403026762433590996871425687119902565380868894709337007499271729377892930539813584733687847584267154387508882655586057165241951333202835840550793733756448272956430166567466482327927831288592046150078047059687811318057335613888609550614140461933699639940344003576078640932103,
  1002639913129576807548934824419637677027746169081983859713548549901871312594822804775874460349897199667545617956274424104713577893471024721598827234397305046302601582759707625670396241608211793992795580739869259770239197902134994452289299777897514045083900613247881025654893520787707385153027300543976041254144006433632322163833931584021]

private def model : ClippedChartReplay 128 541 42 7 where
  core := ⟨⟨(1835873729/1584100000:ℚ),(18406577529/7920500000:ℚ),(877/1250:ℚ),(242384336479/1000000000000:ℚ),(1681776432213/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2042823411/625000000000:ℚ),(4081989673/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(997092383597/1000000000000:ℚ),(33161810853/1250000000000:ℚ),(4081989673/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4141537811/156250000000:ℚ),(-24964665993/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1489898307/100000000000:ℚ),(1013120327/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(99709828527/100000000000:ℚ),(4141537811/156250000000:ℚ),(1013120327/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(198842822783/200000000000:ℚ),(4141537811/156250000000:ℚ),(16447097429/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1489898307/100000000000:ℚ),(18473338083/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(304512512381/312500000000:ℚ),(73211765371/625000000000:ℚ),(18473338083/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(330094519159/5000000000000:ℚ),(34699988071/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4874446886191/5000000000000:ℚ),(290600373389/2500000000000:ℚ),(34699988071/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(290600373389/2500000000000:ℚ),(-54101559887/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9509844728531/10000000000000:ℚ),(290600373389/2500000000000:ℚ),(136874515961/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(330094519159/5000000000000:ℚ),(308449019993/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(823634567353/1000000000000:ℚ),(209374884563/500000000000:ℚ),(308449019993/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1489898307/100000000000:ℚ),(18473338083/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(131809967299/156250000000:ℚ),(1994002728827/5000000000000:ℚ),(20870290319/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9509844728531/10000000000000:ℚ),(105480545829/500000000000:ℚ),(18473338083/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(304512512381/312500000000:ℚ),(73211765371/625000000000:ℚ),(308449019993/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(87731736151/100000000000:ℚ),(77846045203/250000000000:ℚ),(308449019993/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3693409213827/5000000000000:ℚ),(314814058571/625000000000:ℚ),(20870290319/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(823634567353/1000000000000:ℚ),(209374884563/500000000000:ℚ),(34699988071/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1757688673661/2000000000000:ℚ),(154674106859/500000000000:ℚ),(462657349/39062500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(716268979039/1000000000000:ℚ),(411027623/781250000:ℚ),(462657349/39062500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(716268979039/1000000000000:ℚ),(411027623/781250000:ℚ),(132367531253/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8544304406719/10000000000000:ℚ),(154674106859/500000000000:ℚ),(136874515961/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2064843909083/2500000000000:ℚ),(2082233864229/5000000000000:ℚ),(2318500667/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3488225029777/5000000000000:ℚ),(654431664967/1250000000000:ℚ),(23512499217/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1806121384451/2500000000000:ℚ),(314814058571/625000000000:ℚ),(4637947413/62500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(200220290277/250000000000:ℚ),(2082233864229/5000000000000:ℚ),(136874515961/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4136752508643/5000000000000:ℚ),(1994002728827/5000000000000:ℚ),(4637947413/62500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8904315487561/10000000000000:ℚ),(734746494543/2500000000000:ℚ),(132367531253/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3594195022527/5000000000000:ℚ),(654431664967/1250000000000:ℚ),(2318500667/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8698800565727/10000000000000:ℚ),(734746494543/2500000000000:ℚ),(23512499217/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7171467281303/10000000000000:ℚ),(1994002728827/5000000000000:ℚ),(1473073529023/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10638543539153/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7171467281303/10000000000000:ℚ),(1994002728827/5000000000000:ℚ),(1473073529023/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(87731736151/100000000000:ℚ),(77846045203/250000000000:ℚ),(34699988071/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(950702144451/1250000000000:ℚ),(1994002728827/5000000000000:ℚ),(519461827359/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5749158315391/10000000000000:ℚ),(1135503668739/2500000000000:ℚ),(29800365677/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7882621764259/10000000000000:ℚ),(734746494543/2500000000000:ℚ),(80401799113/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3525803969153/5000000000000:ℚ),(1135503668739/2500000000000:ℚ),(519461827359/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2423843364789/10000000000000:ℚ),(1681776432213/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(3990036880537/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(3990036880537/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(3990036880537/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(3990036880537/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(3990036880537/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(3990036880537/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩],![⟨(3990036880537/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(218582529287/2000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩],![⟨(3990036880537/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218582529287/2000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩,⟨(3990036880537/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3990036880537/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-4228341/5000000:ℚ),(-388059/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-924981/1250000:ℚ),(-851027/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-5929523/10000000:ℚ),(-3424319/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 541 42 7 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432191411505770321374878601880827361521342870180183512099670230003435276261671009494211694943126306485524531787464578593994509943404794950902607640314353572431240938145770639430952220627712898697905564465158541938809117853472315456206295210832128 (-15655206575631846895193661/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431475042752069694105220762356310954984877067650796733012353757333143421281615376689378767072427191083173246155686000419034441786776493072474941693647461590415955773056297909574195624017965729996780715713536782387181988205579523944341857389162752 (-31303878325803863659803369/7920500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431063162626182271555771011569198124739845770216243326747639076222673821047754416234898364028925018537150950122759238068931229259919556220179852506894016133697168560801450090713776130447427849830016531685027784957960126187836424480026336489263232 (-7825030150152555197802129/1980125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431012553438513948331779295795734760157037341992239497598097610289810048780511204926774266771353883656796929285786663723148230351321756080114792159235280030159997642359713175816391557837564666208117319160527464902607498639746646956582001051119744 (-6259931859037776164297991/1584100000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431567717733913841386099666672782078476974642670685627857373659443229212159551456991632449533739644815434645382746509747589515806750784402192577421080245469930691502216513182409472783114236862685869496687726743862500625294016899652478724850495746 (-15652361722747824656903817/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432376631234802467560271884352557321144560620657960441564813912256654162030094207561037314626644750440599985262553056534549293030977661167462238373116426717371808097428420071597602950378180283480113941824582235837890716174961413018443153935491331 (-3914012936708612673238419/990062500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3421863646932632182084138051683041701238639060116043279876295967814618920955919168829343846627969120519289288886008495649109542774730526305037758073499376710111105637184144063087725244594588137804764171591972758199436683960029783436647580792115459 (-6243239433409131590142147/1584100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3420322215580587623173048986804791406778630764104763108814867005940955850256527932253986750758728124832759802162155750186614247975653114470406377745950656531543239019900298176776755474956443195881872055285684643246799712374312606457340130046001411 (-15601067716184553531277677/3960250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3431779479286020447967554146689376848789039501103074487522924253258448299317043443894013668137372543800957035423453004358208133281948958845564843725531058369374179800383623861273067021530870612658520668749845308771099345319653776346521065149116546 (-31306655330251596283147269/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431697796109217916121113111648959490815629033778445007837795381925036488574071195330183766929167153841071989572082592366266095793262604493721627721432538621748846576681988149823230573497304713077249155803494549878599563366058308570215124179435650 (-6261182101576724561389977/1584100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3418317044662281340822599532236433904889143557241737656255661692691450172708554763553294267122738003989674710098115788376007652594954975857780240586769442872659406444932957071500530861867519974579882510385551890087737972958405766951369396088647941 (-31183843370546235680431377/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3415980530729910051738760245171180214744703182145691549224973237755353206395129706355379340680779612660837711512182107428236338703039770555892709350848541176607874618582940462684565304813337701847538645135790762732242340897110594570006579867406466 (-31162529097529888870018863/7920500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3431432846723236359743342714788601743310679873230845652128199434560892077389538169879263359701905423044765047216544742545209203322011954470374933776000469751162578989164521233404029705640251050119062948270873945503280047005796138733645465567875201 (-7825873378475436537278133/1980125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3423819354728250258279841097689341338698401939442336148971564660301494968884268948485944453941843642172958671578982515468760720660922773123590696822593682284479931465883762208551428508036825310508844907949277579224357465723791436664659418439397638 (-31234038631742885310494001/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3412554161094801971190837072939959514739347163170213380221926063842682175883626007648211609314842894429096513164895348714239120751842772270838803869535981272224600899321353132087190552319130521063050586825672967393535081071699219768971995432268038 (-6226254227691925760307213/1584100000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432112072552791552466586451724979390645341299287027999545080457505538801812284592913051035841795363685227703971386331095946698533269689237281098120358653793443959735633711766637882580168489940305420553027801177467628091369853572821000580686520448 (-31309689781708976938230663/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3430920295207571166522505348635764017600803969083844778076322006080185890441803681233332654769023536241735025412600186178621641258641875940313524379263513099379396207034730850246198326459158711482628631678671844735442242359419494655812152355631369 (-15649409131462002146564733/3960250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3411600061998410147268535359348566372447738037236966301250646340881359996828525485636008135175267146383595613826271174083373610310450714707859123963637347463441455181423998433450617675688650555172876995530232390843535746232533892271504377818296586 (-15561283668446359631106531/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3424548512525258863490733076507067297393891518759059741811797246887375448496537020351316794341182629614854508876492003163024611711626404403591533980802510056287194582411628437053686308149717534735380270378972486316855423030334599439409950353068296 (-3905086298401999113265539/990062500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421959994531801154491134339990242225704620200835184233717795214001564484844480318716328472906238697251597025646231376977952519305816489280114760460337535131230726293093159917664498017362244982263416616579337282216976064406878195756086666026987650 (-31217076899883238566982743/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419175785942897036559947486037901193024181678912336321614330753529073289301558376717244305120574080547119004103349364207709787234871709487082309478842004981789953632469141352797304013627258850368208411707257989140476579752157245771386146790932610 (-15595839014930159907396117/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397027324830802409193069279366407945774551089802918329657943280942086165420095281722231001134411861700693169808060902692103901847496384637638207934402207224160356671894779477926037375130866169654186985074944000595757908090909633885719423225082123 (-7747406617431930042814293/1980125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3394082328534499215786581218681577760992249564295578863864134714432246741680185770955130873135858293714887093899001202411703470162058301142239991965517541817672722123703767585489430364535118775954923076689153019500273896886856816769085417261908098 (-30962760604579363761713433/7920500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3428348499344058811577616746567104378901171768359967547926406177927743859275459530496817563079433836737817408869918127343909371648218322326374483400420923510005409726369795127861844677585783332008044268038260562177500194594935020197134321502564620 (-3127535615897885181925359/792050000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3432433361451344552458060258288857109248334746345442757987028334010783410709207643983696469897540705116806886135113004230470644994384915502219632733569173914422417263984563305948845947873769304298396085195091315644165033760852670918159358358630668 (-15656310773741067832352649/3960250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3364725795914323979427986834219024592782624491033979454826968444150070747812946831301419657006859346546656534928029865201839083934009390044620416838972625660303775457176328518636605631810166324151476496270823119684702949900694609635093327740088449 (-30903177016399330413964779/7920500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3006232867114639374020496785887658005910090214564439214414521767433869475368994429795423358696461952587771160863258822179678806619325700899322495123781386384703190476372375658964989077065026512569779809996795570155853651401540403748834491296129296 (-15630821164100740396414461/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2771363310990801770364354081883120357031682279972973340237786460900198029906572421127738207503736663766124386331302626740399461801428993529983500017069624242990781563237732263133397117432302144552957004734945716270017653426125623799160752687141137 (-3130314346023705535012173/792050000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3425719947217072126731851244758967862411741996635141538022402402679722796021287208194683736782018470769811100729628189137588251416211452129250035382729386106367020806654458079110217522221554719360252644899594795430313732647150563545534545759744269 (-15625688366685747047102649/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3182967704062453137940957148787755491367813901764024581141051589953320796449623632338505522691486086162758687652534138991172698132936676442621205566343090804358834858561493520080172418718509498529022619233048543934205360445385455890507470249812239 (-31283909830809941422872129/7920500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3426363957595404025995470827901782323629603137072984555356005633567907229124371173009910036486651974612370184728022339748528012430619683749951802797016657483863750233361546808825235269183717465122826737486242662868428047981567259074713707222315284 (-3907156503406986921722979/990062500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3363450798623349069058025850522189181591260029677029116767695192066611470190679869094980550721561360320119877111108155069999739344632536780551668295464863675785783346635984721003108995416900590538813395923773689549221860997017394972084279458312469 (-964663803237557446042911/247515625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2000295193940060800030453360384565583326339443680175919367605902934997799742930416340417806536557554768082242097518894866611282585336096453424848853716384536989162214493005811119692949329594669512971589593669619727798639351409163407543725063020674 (-7764709577110708920951081/1980125000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3414112210389065992034711870357712602617175307305651635890875800496390081695148691785145390494245433538433097095995797297709432587956085589814142094113449044944400749372155443725454144002885808368178022626950543613143143405600461668030330237186176 (-7786371215621810112496989/1980125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2575443502548475338411602696323754895056180837133635713734968501223730199770244081501533533939929361727794659610366948313330904544245989633707734503871932734912216150731728157331981051548373041572739782286797850929642094133459316991757809480470810 (-15626419888666558432493391/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3253025744687064485440330675563424677352184076140859839568640325762395015037017791619850164730234521957063294176066890857550641138844051407373950456552794046740798874914627486588137102924603094436149463083705205109586967547948547285582536774713474 (-488555674798341792589497/123757812500000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279370053881048958278231570276349873479601446447592222529667596153925758418204351802693311056557642751919423126494135932524148635635493008923704366275497886521910468244384804045309714657399237087417380684620643780778261922014955015764254147403907 (-30961928788316675308016457/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3032686391091893833022331426669725594147083044896046263541149407484190601384380376107016584011372544272158240665164304104794030289248947020089496352556592200256206534434281951213160840854350145611943820709365005205836728018787135760578703896678529 (-31295804843926021668600669/7920500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2280127978839679926525723425731534122115627592466758560017389191561885689372061216827281032895975236959129086545425201392246625536374367357179213803203923562798529535846146982659874877146265435907087300428023712708104807456067725380425267381383445 (-889303049296386985768161/226300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1438069445208704729927400522944490119655171939359412354061807232048640381338851163287739655823594367185258519782991695604245385541575662491060585602292723016779602025162897087649383719824853153203583258910512990788088166806509776851873682677727519 (-15490726997952771256881621/3960250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2525675760998352960853905261447453906147888432407074929589907747429803550399196441414684166211223850337132270943467347483618088590265213932280873628034957114752722888180334230039861891449021109975602801350665283511854479576272637313126470532288792 (-2236367716744076058035883/565750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1665843765131193107465925187516604664744775412797498438274187023158605799313543951377171629285385853085708844732313354336585048590994314981065543730266743504858786407888937316380582715761255426492644517663516294539743343565960690787844977849131290 (-7820210071416117133725471/1980125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2563954982525388110043070315702966534689976409386433993282605786180315738388457268435198720152405929499720819210307899460049333251957255497737900105391777482551457908323787773972425724850725602503293876286765974679235649435531962820759429883244672 (-31280764693830475599120789/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2144039117838603372868560491811436098110819192681790392298083209647406280364889296895825565801470047158975575938578938004067250728552585899441929448955475645088346384462300331857540433069792464788981864703475740288145752177106915842755961370800258 (-15573291517057463032773099/3960250000000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3394741185663716920512003659370172114627059741899541234372262256734306313879923196270602234344232049637466344712359166114378398162812556873070657596352506731449219405110253143616725452376720791069009642258822874440333805131396065884371392231813388 (-6193754251052582967165309/1584100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3382648272644923986034681520449502362504128583602364543215782819842279581616751038696757873143390615555073180056489061170752615627560255873687946936037460712550517151245052590892538628036424810871937448295679447067197117609286452415839389865103628 (-15429226280739737909654301/3960250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3157078877557483103063098164864918725949652796660196488092833553779923583574501424142691754758367881484846280122994975345407817067940703404478866210263978337702507213917129196072827854061784441531714570708497113866541309123128848567723863585435777 (-15433494540683371613201187/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3131140535835962769524520243477981527462958766120048434478831858531727610246901515163451824565727174504305696258827297817756947593772207927834717949756675575144245885837100398219907079395595193910889460124094156401974042438151733437213204559532305 (-31263569152954143091575807/7920500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3118847087492488404196354682610449443995743297320151006901801038730034708787936449840600574029916798402592516505867052284414503940315516744294686543506374180657273656628618522951525731771616711273084344501994733070288389374066010229334601043562765 (-15456137464382811336151857/3960250000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3373871212131401392718551768281927015807896221246410638787650946459780045910861625249576018248148706926021134410408523435523024844691676448339613935135244035058805440678812829792237927634849519215331246121020885884248868113656634905495410212114708 (-30778383077591495161619571/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3155987094381824849331164597903624248894643063516530770738279522272199943334433144516108311905797170002614988709669044632450436912676084677794235188827465861409941457448606666838339308441357850968434865853948570273512936322062431426142857685049620 (-31148847162171117899610327/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3425680720538416824209564809670115048149436318049514048336029544589478222398480064737631502043804674906520716561417701818845907738413985921779061133215050633669534331398470233773838357858080879949728547423216320979322892182337023936603318305833244 (-31251019098475060309463631/7920500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2882303364854301935898243605660824332707310237961656684472133212562398908210962688480898979776655799982411265841683052100266831855008297032016542213743417289317676020201550621122023045278123526752870269643876961256332415281316340646419079033016451 (-31104121105930540858532949/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2968909307499878805514006060992097399884432391403360036711200711074885679346788164890011014471921779572954391984516841356898463082748225723628232035438601191797942949834638852635852198785305416801201852690759852048500250398049822779867801852240148 (-1118309055656579060233359/282875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2850481698554608254526067984030934834840129984182203606800482608458775417139282318312302761161771812654433064863146065048687722262446878155973795811967088836603956031839810655907362808055709929369795291210605636226770529502597516810698479127072898 (-31160782439505476408290707/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2976274572238828322571038926705681372107566351708094714884952229839709610051848584001774662866673069971038680413735588647446353179349682851343183639884384563796130401999890480092729330431538447428030305044131050387234992601688131508690765327233154 (-625554731176605183218571/158410000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2993206926966940261767840064784844165283432917118077211374727014665237846970110257510923419664244302320273893895814604813892066609922615130619132581889511381024240393207183780291476838385505922051659993654391037553217826538703753372514882448531587 (-7765873634410807500626553/1980125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2085230434313162615489424053277736514839883942048503649812230246426709818416554535761890013076953533740607409371869920636176606416608248908607554796316080077546982814731545255636359970722993935443747603585201090436514400142495085407244499233026332 (-3119090157864234214777941/792050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2594774362905639304741275344565035980795179609441683091598449826587538728119841995699926187225733994090950861872299850933853826716602855741400550579107297885192268599147583161048361070142093310373870939432659397976624077314389882523988954833207426 (-6193987829293530673954143/1584100000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2865710167219668203242159864254750750303737164249425223724048699328639549594451080057042931585484329729736110439481747817373570369709590958798071031130120857519510617401429969339146276256203787081113734460611488749337167408223287854526782331072780 (-15644749657854824184408159/3960250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3231366809603295651311574482829728440319553189608595089678773029376917606743398875630694648082709720304294627799681807121219666001320867211675377914506610665291520957327144100143622211785601640785338658819850089015660062055665270482710975164408076 (-15617019909926269354460487/3960250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3304700486271127878114759717403365828272507532254322008117722228656325035911914122378560251875936510492795095257433626876416732182092539060860725816950215817945763445983663636804863320393068708490490390080275569279196125126795187455590657812029569 (-6184611296746721669563353/1584100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3012483713894562355675622535008329115618863467049546561899983542192594101345299207307748146839338430336988173106893848840018050392359674572287310746836798238347996489953123201621643406965462613419226559312160011655574992315681012982506443702087952 (-31261397835612212035538979/7920500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2602221727572292807122925272087833302819997287326612330461503697358030833303780136048671835200749028068798474703518715654792066736775536313037663888167851460791663700450551085264810889204306711824561616177125009128395430996793673315990236275101826 (-31178339749363953936040017/7920500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389834907528480581768727422240094267959241740384164337059741732390779992317472006546106322921908709103279643415724710828983694764170872358982748717435426778599630028745170332110185019530098878679028333455329977050543116101585702228261329478103168 (-31027078456224842527408023/7920500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2767050407999298134507363092936438286842016726966796651565414079095745370305729135692014194126570534256876320842348565235334402083881121197670805762175145297269943304332429960152277709199939799631198993612202466243082553185676709194476148612649088 (-7807366041588115735496331/1980125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393187862213413742053879091392894018070331775525152229785465102149581791598613372195741314313934341794438594257099806125874034205382529256307141744130131156722800508365074000530959835808670182574490482657350863338502412033075290934699646079680642 (-31208931234135398698734483/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2292438982814903876446743795910435265686480314656891708972067776993547839408552734516708189599196757583718231561922226104750196745565932992662593859782890526202243712002029114637613840403661711918419945638645722008971745870807279573033807137976450 (-30774585286761093985167987/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2787727477957824602240873509464564078048814294833902854305411445424583534392991854908240524218326806119213040156886177268849637669638038263999887791728840140726578610830240090123885318270431388553747243008173529537914562060441885259505862105145628 (-3114370296420618138294969/792050000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3428201256040976421294862229652813716043105826489701674376765026635243562245085141557590361944314323277304615793014414475709427606428384230858406967258912447439152878933179959852084772279007123831488605486382792209748551597457242575206214611128588 (-15637006642719637536675999/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2909243054805734483782415126054702650069952749651460756195723782795815727546826524968279371983674207160689600276482810563388628608462952988519214953512229377038967863789022116182977110795723711402229335593562540798640137211215323692287916725891202 (-30828982079294894177771883/7920500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379398944002396036265305649562888327790381566367230717216180415529051443335461148429064381935929254108274550391318353905240543573699135096549983793971555505460074664897821766505838281851487265394092048052057464209429823903016342262630905195528322 (-30828810777926770090432809/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2771570957127750674756728730860645775894436979373192328254394343173904856308266982838844139448087234306330141986605780926355255451802961675131528728314503966023197950013330546528317047442231160887167283103646156954055618605264239207210326837088545 (-1249749876147062294613813/316820000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2676425345701233247700632554864683470928949106640931356917182003594416775582502644671348278400724682878817655718850490217856721527433104925656535227123661650716049108171594722174418255467970562884218640935722742684883120068036209404555617147330849 (-15641911406467439882937549/3960250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2413936847749476047312465442934967488149249808540851202670256179120013854558182239753267528502583690592562010027618551588217067230010088025882472728933106407970937583008143386951278960482293805634279026709371614252845554558078386340836885254504578 (-15560767929032340711839889/3960250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2086977037343674878384922853843199602143008901738638672641232905197877018661958247192772904568407124892860228077280387708592151655889994439590813717401095871792282767119252483289005048342761204975213622836315812679100181215099487824098060699168896 (-15656223788419246089539547/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1885445730099040268498140772909511168396706611881629303282298231003011408245030980792915332965263505462390229545003622458824633763000345234148265948143579229809206520302195410342424373848463914448357304907711569835095075119783276933338259973329025 (-15626702094076468282649691/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2200465366691652156932907701496328724520604445961279280891491826857569987394920066297048396555585008732546597235453353616886691961870282991393268381818912500130255316776359518757385994845332953080403794955658973450340417408888750490828504472260738 (-15632456202822174985393809/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2086394133066356883280017294920167679578916037342962793960259169648005343219109479939363442114961894984198728552673510833101829158264428798520487845035694934848420547660775377358657384885916113501804336763708633780489403518982868365774187725262978 (-15601022347007224508556849/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1267476448632995108867800022640844253843405271893749045089319381594902110989758673740903680547082058507462067974551819780946071808904705521551390129351615955586819384928803381209318620285010998687242992818405535863060007853150506054400527633465474 (-15316106652882621775301373/3960250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2866852507489132597350872319050325120937402915927964889704800577571536655540849468291799424667152081004294647341158672976339590707073067061647210530796633115034678848737240282908130028373145239860772373762728178919146389541953873799182041924882721 (-30814724901072055680144573/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2402664960054663385265227026925088005709062959600641822570474225961625782095736564418947559703946102515955255179279588716310698397173541387936530214629520652099889131329034672554811456199719916608954719453476404421736127152777512095833085236408450 (-30825390607199739689434707/7920500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1292044695717078338346976362223266438798735394895549939845275438450318185368866122385996594434115225680120596367966494734894241576298787051705043262507492830266097467626693554910296249443840802275650697848245317571686365536334042056064185259430177 (-31311128526831628992307101/7920500000000000000000000:ℚ) true)))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (511/160:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤541) (j : Fin n) :
    Fin 541 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough541 : ∀ j : Fin 29,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 64 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough384 offset
    rwa [atIndex] at valid
  by_cases h448 : j.val<448
  · let offset : Fin 64 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough448 offset
    rwa [atIndex] at valid
  by_cases h512 : j.val<512
  · let offset : Fin 64 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough512 offset
    rwa [atIndex] at valid
  by_cases h541 : j.val<541
  · let offset : Fin 29 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough541 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 541 42 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432191411505770321374878601880827361521342870180183512099670230003435276261671009494211694943126306485524531787464578593994509943404794950902607640314353572431240938145770639430952220627712898697905564465158541938809117853472315456206295210832128 (-15655206575631846895193661/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431475042752069694105220762356310954984877067650796733012353757333143421281615376689378767072427191083173246155686000419034441786776493072474941693647461590415955773056297909574195624017965729996780715713536782387181988205579523944341857389162752 (-31303878325803863659803369/7920500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431063162626182271555771011569198124739845770216243326747639076222673821047754416234898364028925018537150950122759238068931229259919556220179852506894016133697168560801450090713776130447427849830016531685027784957960126187836424480026336489263232 (-7825030150152555197802129/1980125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431012553438513948331779295795734760157037341992239497598097610289810048780511204926774266771353883656796929285786663723148230351321756080114792159235280030159997642359713175816391557837564666208117319160527464902607498639746646956582001051119744 (-6259931859037776164297991/1584100000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 541 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3431567717733913841386099666672782078476974642670685627857373659443229212159551456991632449533739644815434645382746509747589515806750784402192577421080245469930691502216513182409472783114236862685869496687726743862500625294016899652478724850495746 (-15652361722747824656903817/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432376631234802467560271884352557321144560620657960441564813912256654162030094207561037314626644750440599985262553056534549293030977661167462238373116426717371808097428420071597602950378180283480113941824582235837890716174961413018443153935491331 (-3914012936708612673238419/990062500000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 541 42 7 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 3421863646932632182084138051683041701238639060116043279876295967814618920955919168829343846627969120519289288886008495649109542774730526305037758073499376710111105637184144063087725244594588137804764171591972758199436683960029783436647580792115459 (-6243239433409131590142147/1584100000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 541 42 7 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 3420322215580587623173048986804791406778630764104763108814867005940955850256527932253986750758728124832759802162155750186614247975653114470406377745950656531543239019900298176776755474956443195881872055285684643246799712374312606457340130046001411 (-15601067716184553531277677/3960250000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 541 42 7 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 541 42 7 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3431779479286020447967554146689376848789039501103074487522924253258448299317043443894013668137372543800957035423453004358208133281948958845564843725531058369374179800383623861273067021530870612658520668749845308771099345319653776346521065149116546 (-31306655330251596283147269/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431697796109217916121113111648959490815629033778445007837795381925036488574071195330183766929167153841071989572082592366266095793262604493721627721432538621748846576681988149823230573497304713077249155803494549878599563366058308570215124179435650 (-6261182101576724561389977/1584100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3418317044662281340822599532236433904889143557241737656255661692691450172708554763553294267122738003989674710098115788376007652594954975857780240586769442872659406444932957071500530861867519974579882510385551890087737972958405766951369396088647941 (-31183843370546235680431377/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3415980530729910051738760245171180214744703182145691549224973237755353206395129706355379340680779612660837711512182107428236338703039770555892709350848541176607874618582940462684565304813337701847538645135790762732242340897110594570006579867406466 (-31162529097529888870018863/7920500000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 541 42 7 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 3431432846723236359743342714788601743310679873230845652128199434560892077389538169879263359701905423044765047216544742545209203322011954470374933776000469751162578989164521233404029705640251050119062948270873945503280047005796138733645465567875201 (-7825873378475436537278133/1980125000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 541 42 7 :=
  .split 1 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 541 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3423819354728250258279841097689341338698401939442336148971564660301494968884268948485944453941843642172958671578982515468760720660922773123590696822593682284479931465883762208551428508036825310508844907949277579224357465723791436664659418439397638 (-31234038631742885310494001/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3412554161094801971190837072939959514739347163170213380221926063842682175883626007648211609314842894429096513164895348714239120751842772270838803869535981272224600899321353132087190552319130521063050586825672967393535081071699219768971995432268038 (-6226254227691925760307213/1584100000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 541 42 7 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 541 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3432112072552791552466586451724979390645341299287027999545080457505538801812284592913051035841795363685227703971386331095946698533269689237281098120358653793443959735633711766637882580168489940305420553027801177467628091369853572821000580686520448 (-31309689781708976938230663/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3430920295207571166522505348635764017600803969083844778076322006080185890441803681233332654769023536241735025412600186178621641258641875940313524379263513099379396207034730850246198326459158711482628631678671844735442242359419494655812152355631369 (-15649409131462002146564733/3960250000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 541 42 7 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 3411600061998410147268535359348566372447738037236966301250646340881359996828525485636008135175267146383595613826271174083373610310450714707859123963637347463441455181423998433450617675688650555172876995530232390843535746232533892271504377818296586 (-15561283668446359631106531/3960250000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 541 42 7 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 3424548512525258863490733076507067297393891518759059741811797246887375448496537020351316794341182629614854508876492003163024611711626404403591533980802510056287194582411628437053686308149717534735380270378972486316855423030334599439409950353068296 (-3905086298401999113265539/990062500000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 541 42 7 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 541 42 7 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421959994531801154491134339990242225704620200835184233717795214001564484844480318716328472906238697251597025646231376977952519305816489280114760460337535131230726293093159917664498017362244982263416616579337282216976064406878195756086666026987650 (-31217076899883238566982743/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419175785942897036559947486037901193024181678912336321614330753529073289301558376717244305120574080547119004103349364207709787234871709487082309478842004981789953632469141352797304013627258850368208411707257989140476579752157245771386146790932610 (-15595839014930159907396117/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397027324830802409193069279366407945774551089802918329657943280942086165420095281722231001134411861700693169808060902692103901847496384637638207934402207224160356671894779477926037375130866169654186985074944000595757908090909633885719423225082123 (-7747406617431930042814293/1980125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3394082328534499215786581218681577760992249564295578863864134714432246741680185770955130873135858293714887093899001202411703470162058301142239991965517541817672722123703767585489430364535118775954923076689153019500273896886856816769085417261908098 (-30962760604579363761713433/7920500000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 541 42 7 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 3428348499344058811577616746567104378901171768359967547926406177927743859275459530496817563079433836737817408869918127343909371648218322326374483400420923510005409726369795127861844677585783332008044268038260562177500194594935020197134321502564620 (-3127535615897885181925359/792050000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 541 42 7 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 541 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3432433361451344552458060258288857109248334746345442757987028334010783410709207643983696469897540705116806886135113004230470644994384915502219632733569173914422417263984563305948845947873769304298396085195091315644165033760852670918159358358630668 (-15656310773741067832352649/3960250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3364725795914323979427986834219024592782624491033979454826968444150070747812946831301419657006859346546656534928029865201839083934009390044620416838972625660303775457176328518636605631810166324151476496270823119684702949900694609635093327740088449 (-30903177016399330413964779/7920500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3006232867114639374020496785887658005910090214564439214414521767433869475368994429795423358696461952587771160863258822179678806619325700899322495123781386384703190476372375658964989077065026512569779809996795570155853651401540403748834491296129296 (-15630821164100740396414461/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2771363310990801770364354081883120357031682279972973340237786460900198029906572421127738207503736663766124386331302626740399461801428993529983500017069624242990781563237732263133397117432302144552957004734945716270017653426125623799160752687141137 (-3130314346023705535012173/792050000000000000000000:ℚ) true))))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 541 42 7 :=
  .split 1 false packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 541 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3425719947217072126731851244758967862411741996635141538022402402679722796021287208194683736782018470769811100729628189137588251416211452129250035382729386106367020806654458079110217522221554719360252644899594795430313732647150563545534545759744269 (-15625688366685747047102649/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3182967704062453137940957148787755491367813901764024581141051589953320796449623632338505522691486086162758687652534138991172698132936676442621205566343090804358834858561493520080172418718509498529022619233048543934205360445385455890507470249812239 (-31283909830809941422872129/7920500000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 541 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3426363957595404025995470827901782323629603137072984555356005633567907229124371173009910036486651974612370184728022339748528012430619683749951802797016657483863750233361546808825235269183717465122826737486242662868428047981567259074713707222315284 (-3907156503406986921722979/990062500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3363450798623349069058025850522189181591260029677029116767695192066611470190679869094980550721561360320119877111108155069999739344632536780551668295464863675785783346635984721003108995416900590538813395923773689549221860997017394972084279458312469 (-964663803237557446042911/247515625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2000295193940060800030453360384565583326339443680175919367605902934997799742930416340417806536557554768082242097518894866611282585336096453424848853716384536989162214493005811119692949329594669512971589593669619727798639351409163407543725063020674 (-7764709577110708920951081/1980125000000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 541 42 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3414112210389065992034711870357712602617175307305651635890875800496390081695148691785145390494245433538433097095995797297709432587956085589814142094113449044944400749372155443725454144002885808368178022626950543613143143405600461668030330237186176 (-7786371215621810112496989/1980125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2575443502548475338411602696323754895056180837133635713734968501223730199770244081501533533939929361727794659610366948313330904544245989633707734503871932734912216150731728157331981051548373041572739782286797850929642094133459316991757809480470810 (-15626419888666558432493391/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3253025744687064485440330675563424677352184076140859839568640325762395015037017791619850164730234521957063294176066890857550641138844051407373950456552794046740798874914627486588137102924603094436149463083705205109586967547948547285582536774713474 (-488555674798341792589497/123757812500000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 541 42 7 :=
  .split 0 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 541 42 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279370053881048958278231570276349873479601446447592222529667596153925758418204351802693311056557642751919423126494135932524148635635493008923704366275497886521910468244384804045309714657399237087417380684620643780778261922014955015764254147403907 (-30961928788316675308016457/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3032686391091893833022331426669725594147083044896046263541149407484190601384380376107016584011372544272158240665164304104794030289248947020089496352556592200256206534434281951213160840854350145611943820709365005205836728018787135760578703896678529 (-31295804843926021668600669/7920500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2280127978839679926525723425731534122115627592466758560017389191561885689372061216827281032895975236959129086545425201392246625536374367357179213803203923562798529535846146982659874877146265435907087300428023712708104807456067725380425267381383445 (-889303049296386985768161/226300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1438069445208704729927400522944490119655171939359412354061807232048640381338851163287739655823594367185258519782991695604245385541575662491060585602292723016779602025162897087649383719824853153203583258910512990788088166806509776851873682677727519 (-15490726997952771256881621/3960250000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 541 42 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2525675760998352960853905261447453906147888432407074929589907747429803550399196441414684166211223850337132270943467347483618088590265213932280873628034957114752722888180334230039861891449021109975602801350665283511854479576272637313126470532288792 (-2236367716744076058035883/565750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1665843765131193107465925187516604664744775412797498438274187023158605799313543951377171629285385853085708844732313354336585048590994314981065543730266743504858786407888937316380582715761255426492644517663516294539743343565960690787844977849131290 (-7820210071416117133725471/1980125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2563954982525388110043070315702966534689976409386433993282605786180315738388457268435198720152405929499720819210307899460049333251957255497737900105391777482551457908323787773972425724850725602503293876286765974679235649435531962820759429883244672 (-31280764693830475599120789/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2144039117838603372868560491811436098110819192681790392298083209647406280364889296895825565801470047158975575938578938004067250728552585899441929448955475645088346384462300331857540433069792464788981864703475740288145752177106915842755961370800258 (-15573291517057463032773099/3960250000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 541 42 7 :=
  .split 0 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 541 42 7 :=
  .split 2 false packedTree28 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 541 42 7 :=
  .split 1 false packedTree25 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 541 42 7 :=
  .split 0 false packedTree24 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 541 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3394741185663716920512003659370172114627059741899541234372262256734306313879923196270602234344232049637466344712359166114378398162812556873070657596352506731449219405110253143616725452376720791069009642258822874440333805131396065884371392231813388 (-6193754251052582967165309/1584100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3382648272644923986034681520449502362504128583602364543215782819842279581616751038696757873143390615555073180056489061170752615627560255873687946936037460712550517151245052590892538628036424810871937448295679447067197117609286452415839389865103628 (-15429226280739737909654301/3960250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3157078877557483103063098164864918725949652796660196488092833553779923583574501424142691754758367881484846280122994975345407817067940703404478866210263978337702507213917129196072827854061784441531714570708497113866541309123128848567723863585435777 (-15433494540683371613201187/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3131140535835962769524520243477981527462958766120048434478831858531727610246901515163451824565727174504305696258827297817756947593772207927834717949756675575144245885837100398219907079395595193910889460124094156401974042438151733437213204559532305 (-31263569152954143091575807/7920500000000000000000000:ℚ) true))))

private theorem packedTree35OK : packedTree35.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 3118847087492488404196354682610449443995743297320151006901801038730034708787936449840600574029916798402592516505867052284414503940315516744294686543506374180657273656628618522951525731771616711273084344501994733070288389374066010229334601043562765 (-15456137464382811336151857/3960250000000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 541 42 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3373871212131401392718551768281927015807896221246410638787650946459780045910861625249576018248148706926021134410408523435523024844691676448339613935135244035058805440678812829792237927634849519215331246121020885884248868113656634905495410212114708 (-30778383077591495161619571/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3155987094381824849331164597903624248894643063516530770738279522272199943334433144516108311905797170002614988709669044632450436912676084677794235188827465861409941457448606666838339308441357850968434865853948570273512936322062431426142857685049620 (-31148847162171117899610327/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3425680720538416824209564809670115048149436318049514048336029544589478222398480064737631502043804674906520716561417701818845907738413985921779061133215050633669534331398470233773838357858080879949728547423216320979322892182337023936603318305833244 (-31251019098475060309463631/7920500000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 541 42 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2882303364854301935898243605660824332707310237961656684472133212562398908210962688480898979776655799982411265841683052100266831855008297032016542213743417289317676020201550621122023045278123526752870269643876961256332415281316340646419079033016451 (-31104121105930540858532949/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2968909307499878805514006060992097399884432391403360036711200711074885679346788164890011014471921779572954391984516841356898463082748225723628232035438601191797942949834638852635852198785305416801201852690759852048500250398049822779867801852240148 (-1118309055656579060233359/282875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2850481698554608254526067984030934834840129984182203606800482608458775417139282318312302761161771812654433064863146065048687722262446878155973795811967088836603956031839810655907362808055709929369795291210605636226770529502597516810698479127072898 (-31160782439505476408290707/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2976274572238828322571038926705681372107566351708094714884952229839709610051848584001774662866673069971038680413735588647446353179349682851343183639884384563796130401999890480092729330431538447428030305044131050387234992601688131508690765327233154 (-625554731176605183218571/158410000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 541 42 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2993206926966940261767840064784844165283432917118077211374727014665237846970110257510923419664244302320273893895814604813892066609922615130619132581889511381024240393207183780291476838385505922051659993654391037553217826538703753372514882448531587 (-7765873634410807500626553/1980125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2085230434313162615489424053277736514839883942048503649812230246426709818416554535761890013076953533740607409371869920636176606416608248908607554796316080077546982814731545255636359970722993935443747603585201090436514400142495085407244499233026332 (-3119090157864234214777941/792050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2594774362905639304741275344565035980795179609441683091598449826587538728119841995699926187225733994090950861872299850933853826716602855741400550579107297885192268599147583161048361070142093310373870939432659397976624077314389882523988954833207426 (-6193987829293530673954143/1584100000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 541 42 7 :=
  .split 0 true packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 541 42 7 :=
  .split 2 false packedTree37 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 541 42 7 :=
  .split 1 false packedTree36 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 541 42 7 :=
  .split 0 false packedTree35 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 541 42 7 :=
  .split 2 true packedTree34 packedTree43

private theorem packedTree44OK : packedTree44.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 541 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2865710167219668203242159864254750750303737164249425223724048699328639549594451080057042931585484329729736110439481747817373570369709590958798071031130120857519510617401429969339146276256203787081113734460611488749337167408223287854526782331072780 (-15644749657854824184408159/3960250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3231366809603295651311574482829728440319553189608595089678773029376917606743398875630694648082709720304294627799681807121219666001320867211675377914506610665291520957327144100143622211785601640785338658819850089015660062055665270482710975164408076 (-15617019909926269354460487/3960250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3304700486271127878114759717403365828272507532254322008117722228656325035911914122378560251875936510492795095257433626876416732182092539060860725816950215817945763445983663636804863320393068708490490390080275569279196125126795187455590657812029569 (-6184611296746721669563353/1584100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3012483713894562355675622535008329115618863467049546561899983542192594101345299207307748146839338430336988173106893848840018050392359674572287310746836798238347996489953123201621643406965462613419226559312160011655574992315681012982506443702087952 (-31261397835612212035538979/7920500000000000000000000:ℚ) true))))

private theorem packedTree45OK : packedTree45.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 2602221727572292807122925272087833302819997287326612330461503697358030833303780136048671835200749028068798474703518715654792066736775536313037663888167851460791663700450551085264810889204306711824561616177125009128395430996793673315990236275101826 (-31178339749363953936040017/7920500000000000000000000:ℚ) true)

private theorem packedTree46OK : packedTree46.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 3389834907528480581768727422240094267959241740384164337059741732390779992317472006546106322921908709103279643415724710828983694764170872358982748717435426778599630028745170332110185019530098878679028333455329977050543116101585702228261329478103168 (-31027078456224842527408023/7920500000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 541 42 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2767050407999298134507363092936438286842016726966796651565414079095745370305729135692014194126570534256876320842348565235334402083881121197670805762175145297269943304332429960152277709199939799631198993612202466243082553185676709194476148612649088 (-7807366041588115735496331/1980125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393187862213413742053879091392894018070331775525152229785465102149581791598613372195741314313934341794438594257099806125874034205382529256307141744130131156722800508365074000530959835808670182574490482657350863338502412033075290934699646079680642 (-31208931234135398698734483/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2292438982814903876446743795910435265686480314656891708972067776993547839408552734516708189599196757583718231561922226104750196745565932992662593859782890526202243712002029114637613840403661711918419945638645722008971745870807279573033807137976450 (-30774585286761093985167987/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2787727477957824602240873509464564078048814294833902854305411445424583534392991854908240524218326806119213040156886177268849637669638038263999887791728840140726578610830240090123885318270431388553747243008173529537914562060441885259505862105145628 (-3114370296420618138294969/792050000000000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 541 42 7 :=
  .split 1 false packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 541 42 7 :=
  .split 2 false packedTree46 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 541 42 7 :=
  .split 0 false packedTree45 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 541 42 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3428201256040976421294862229652813716043105826489701674376765026635243562245085141557590361944314323277304615793014414475709427606428384230858406967258912447439152878933179959852084772279007123831488605486382792209748551597457242575206214611128588 (-15637006642719637536675999/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2909243054805734483782415126054702650069952749651460756195723782795815727546826524968279371983674207160689600276482810563388628608462952988519214953512229377038967863789022116182977110795723711402229335593562540798640137211215323692287916725891202 (-30828982079294894177771883/7920500000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 541 42 7 :=
  .split 2 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 541 42 7 :=
  .split 1 true packedTree44 packedTree53

private theorem packedTree54OK : packedTree54.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 541 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3379398944002396036265305649562888327790381566367230717216180415529051443335461148429064381935929254108274550391318353905240543573699135096549983793971555505460074664897821766505838281851487265394092048052057464209429823903016342262630905195528322 (-30828810777926770090432809/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2771570957127750674756728730860645775894436979373192328254394343173904856308266982838844139448087234306330141986605780926355255451802961675131528728314503966023197950013330546528317047442231160887167283103646156954055618605264239207210326837088545 (-1249749876147062294613813/316820000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 2676425345701233247700632554864683470928949106640931356917182003594416775582502644671348278400724682878817655718850490217856721527433104925656535227123661650716049108171594722174418255467970562884218640935722742684883120068036209404555617147330849 (-15641911406467439882937549/3960250000000000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 2413936847749476047312465442934967488149249808540851202670256179120013854558182239753267528502583690592562010027618551588217067230010088025882472728933106407970937583008143386951278960482293805634279026709371614252845554558078386340836885254504578 (-15560767929032340711839889/3960250000000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 541 42 7 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2086977037343674878384922853843199602143008901738638672641232905197877018661958247192772904568407124892860228077280387708592151655889994439590813717401095871792282767119252483289005048342761204975213622836315812679100181215099487824098060699168896 (-15656223788419246089539547/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1885445730099040268498140772909511168396706611881629303282298231003011408245030980792915332965263505462390229545003622458824633763000345234148265948143579229809206520302195410342424373848463914448357304907711569835095075119783276933338259973329025 (-15626702094076468282649691/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2200465366691652156932907701496328724520604445961279280891491826857569987394920066297048396555585008732546597235453353616886691961870282991393268381818912500130255316776359518757385994845332953080403794955658973450340417408888750490828504472260738 (-15632456202822174985393809/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2086394133066356883280017294920167679578916037342962793960259169648005343219109479939363442114961894984198728552673510833101829158264428798520487845035694934848420547660775377358657384885916113501804336763708633780489403518982868365774187725262978 (-15601022347007224508556849/3960250000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 1267476448632995108867800022640844253843405271893749045089319381594902110989758673740903680547082058507462067974551819780946071808904705521551390129351615955586819384928803381209318620285010998687242992818405535863060007853150506054400527633465474 (-15316106652882621775301373/3960250000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 541 42 7 :=
  .split 0 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 541 42 7 :=
  .split 0 false packedTree57 packedTree60

private theorem packedTree61OK : packedTree61.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 541 42 7 :=
  .split 2 false packedTree56 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 541 42 7 :=
  .split 1 false packedTree55 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 541 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2866852507489132597350872319050325120937402915927964889704800577571536655540849468291799424667152081004294647341158672976339590707073067061647210530796633115034678848737240282908130028373145239860772373762728178919146389541953873799182041924882721 (-30814724901072055680144573/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2402664960054663385265227026925088005709062959600641822570474225961625782095736564418947559703946102515955255179279588716310698397173541387936530214629520652099889131329034672554811456199719916608954719453476404421736127152777512095833085236408450 (-30825390607199739689434707/7920500000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 541 42 7 :=
  .split 2 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 541 42 7 :=
  .leaf (decodeClippedLeaf 16 1292044695717078338346976362223266438798735394895549939845275438450318185368866122385996594434115225680120596367966494734894241576298787051705043262507492830266097467626693554910296249443840802275650697848245317571686365536334042056064185259430177 (-31311128526831628992307101/7920500000000000000000000:ℚ) true)

private theorem packedTree66OK : packedTree66.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 541 42 7 :=
  .split 1 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 541 42 7 :=
  .split 0 true packedTree54 packedTree67

private theorem packedTree68OK : packedTree68.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree67OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree68 from rfl]
  exact packedTree68OK

private theorem numeric310Clipped331B0S15Grouped4Support16 (p : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(511/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (511/160:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B0S15Grouped4Support16 (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ))
    (hk : (1835873729/1584100000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(511/160:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((1835873729/1584100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((18406577529/7920500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient30 (1835873729/1584100000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (57503/250000 : ℝ) t a b) :
      (receiver310Rule a b 0 1 2).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 1 2).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 1 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 2 1= -(-((1:ℝ)*P 2 1)) by ring)
      (show (1:ℝ)*P 0 1=(1:ℝ)*P 0 1 from rfl)
      (show (1:ℝ)*P 1 1=(1:ℝ)*P 1 1 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B0S15Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-4228341/5000000:ℚ),(-388059/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-4228341/5000000:ℚ),(-388059/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (4228341/5000000:ℚ) (388059/5000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell30Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-924981/1250000:ℚ),(-851027/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-924981/1250000:ℚ),(-851027/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (924981/1250000:ℚ) (851027/5000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell30Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-5929523/10000000:ℚ),(-3424319/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-5929523/10000000:ℚ),(-3424319/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (5929523/10000000:ℚ) (3424319/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell30Anchor2 p pBox)
  · change rowOk (asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun k => (1:ℚ)*coordForm 1 1 k)-(fun k => (1:ℚ)*coordForm 0 1 k)) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receiver310Order_sound (σ := (1:ℝ)) P 0 1 1 hOrder 1 (by norm_num)


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ : ChartParameters := ⟨(1835873729/1584100000:ℚ),(18406577529/7920500000:ℚ),(877/1250:ℚ),(242384336479/1000000000000:ℚ),(1681776432213/10000000000000:ℚ)⟩

private theorem physical310Clipped331B0S15Grouped4Support16Ordered (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ))
    (hk : (1835873729/1584100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((1835873729/1584100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((18406577529/7920500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(1242384336479/1000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)=(1242384336479/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(14105619797003/10000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)+(((1681776432213/10000000000000:ℚ):ℚ):ℝ)=(14105619797003/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (511/160 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1242384336479/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(511/160:ℚ)) ⟨1242384336479, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14105619797003/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(511/160:ℚ)) ⟨14105619797003, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B0S15Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ))
    (hk : (1835873729/1584100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((1835873729/1584100000:ℚ):ℝ) ((18406577529/7920500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B0S15Grouped4Support16Ordered

#print axioms solution
