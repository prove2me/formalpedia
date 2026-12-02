-- Prove2me | solution 1 for Hlawka310.collision_cases_225_79_236
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T17:33:31.880653+00:00
-- url     : https://prove2.me/submissions/8d48b530-2fc0-439f-b1ba-db1d2ee5ddea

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

private def supportWords_packet0 : Array ℕ := #[606124202936815032672507246278697371282201535551725372407056525161226156354473711189951983259752086084824349266967982003200275237054671539645181801934593250176283383690931106230591251906646775052889975027373735368960695702001585689977061187374432545858279897423100157424269860388229217095086871073561946244282738087211896245448539011509066340849281598764901453001728331595550967616265301884893517877293577490887398,
  213174969350051547771244035589921663334402786419833507234298667159745758198405411876749522398176694595602552360545211605018651389910061597666626674255011856264108934216004583731060436224937146845037269543584766985975304062374881514142704433258682237905234350378865512091945573210408670847731880863869161589666802174652245161836680137574597187037708703083547978132661145278157975861910868310040581110531052780988746,
  48402794428079241245102032903389743826547843681567228100007529015320588176736170365126271739892243838743813769243712377586747625744226225326612310500834455769939350635308636247006298913792332248089741673011082896822264109473169221642025261098950366418143121139139091729139301083432155226405699955839283788926229926345880581864887455298059799276974106481554868833169766681003540059754162863700134810025814168061701,
  331188791099774156651044951200629680528093902810046486010012192119231019574476859464570769197316284011441631841286801479135891030340481869235207035474461922473656622526248033147720026427913869140682587366771970425873891905411361349042119072377928014467622895164956645516491537668819115219443086670753509943689189204335995255478742135927406554947268763714266147043013585766345540843009419550587743850961178896008874,
  614541841579717548563010722555470105229424487726021136091860857362341334981238127896505140074385476204731887662901487014049397038173565079044450961460417168214751783902409259543566076286673212791857424535602573018265386717542033857714115831817935650330615335193689976668338061671812765776499721741283044084573979367442432286498185752666897808108297303457991319247034443192072835169863544795186008441504856751002091,
  532398256007563375255102136391597710767592939867437813303299772785004310632749638529824385008814925682994339930904932932621844166896973270394888297208267446443246971309781504698616882895006278062538738949325664599880788783384668345838259597880132967293893706517770137091796372876602025253193435035856954163545286124244501036850622879248171031648961997909492673159173668083902184905236555052098511567358374793991976,
  510501339466098821361714938304183515272464099827845033745602283291552483078740132687612462293074769056265298738719051690605306801951070056906448012648807027531492647232245934323786835712066775870426676919164]

private def model_packet0 : ClippedChartReplay 64 104 18 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 104 18 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 312284214624760074271692279548679794425600356243046120155919568641789653965166499742113926193869671820267066680331633879728219113332747365591456604939448798485945463475069039346971292379524006340186431146762499472745354354518467250016575705178242 (-1869658417727517258381/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2892736645546454311049548372874142614504191440653675510671263097926538331237841586307590331910090821475368612031338279073395371897973441895123536154104512857917160189638159007176451013721446074599967110880213319651968932732176156640232133709406338 (-928046729822633628843/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2015859772207628289303085000616056436616355825363607567739315146275111656083033164990098610542343329156435242295452987635119903003847299422297815772772252339062151787221006868005635386579794018229300569677366220445436401473228102501739754560163970 (-1849965832920156924921/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1797306013899243855793692206174120831637095939189576259079185182888410427482725237423429747309659971459924949950442045768857607801048197256734815718472720934241023063590171292624768873733456070130480278452262380941348446178853972845095296259248386 (-935558777557466750943/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 239595459977858456945295307107893592122522429258650026361488342919364008709740539984891772746407277696815216024013382846931562231364621547185927752477157547322343700369242620711271619691919064239858301679379271080771170738406461806197714700566784 (-935625254422849257741/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1132882264742138871675863804562394392819216069019865190679476726490507310730116628540415648031847746758033665592549453150715294145280600512467146783078740006863242571328823316431376519216288004585374886517216486518677778523186156855819329839374466 (-1868197843280744525541/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1194916157451651741842954265145692310466738756078756548100439422080538233855111283344469200345985441816332658876315292685179046452262947290913085484232910135289763709686612184156146908377185892547465425320618937316224899061286202805116075065208962 (-1860012921977142580089/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 680654061662354289263073970724913141268814385788987599869388769188132833978130658760854562620617375871346142578241025422949040235302797615095692678707623203986080317272487375083469285388569426263666207133777606909786493994204854503207932350505089 (-232934196685213478217/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 653896934652952388699597189202704235147207559868092684586048704488003165689393862983485378631994739032237338697806847430533376022599148025807146293912479468379374881005339338593261454787328630625631967205034237142051942815339162350265981049143556 (-117519863957457810321/31250000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2150348075322431689366498753783951166655047102170933430423817516066526263510140048061972267739352795264536469498224453921587569703778944031026671030438318143145160869094505996068934261381549131925653916140905024037024781158867982761555693116731522 (-376583337807682036509/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1817429221908940052007468335887496490265480481063768609472495665754234848258570750328096763387017104764423893131707375043071031481734515719571993035333636005650718286191900629747036249597474335330376668852719193936540794404109621793981767866024203 (-233277711209514549033/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1747299630363831929531723855270411801290448448413685966103198089571318611192465886232740550998306651818748221530220516548666488789765563371404595233806547765174764741513467144409247924323027131266541360265655585185186620511350851865248561851191426 (-1871747088189461231889/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1761984707946474749879203244585198454883273023178709501653467655729680807943714226958409775084459639492866345243812273907951053988593176863733099559956428165974145741167557927837484435270445458270794925351905632752591128123681334356882198768435330 (-234162052819646807289/62500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1799536516820904669603047873572937504131731997061650824223613975064944968102846505901491411497441309571022326353512319370843754923644972400719361494715124356033351825517017200210091655237341672304551952687133165023269915894517536888908162219692299 (-117354934906963454661/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1426254583182377427103130165370500739608526747174003651939414002192425257499902196298775095551154066010308112668852222760567541889564099160148932721022897294599265323355759581477379264571402878980208529166084678037944895464694109978342013471568002 (-1881976799988779228649/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1822918143852180185112744366588477401229786308624282488212179674771069110359624613858074956981870284814216946406948530941242207342219055238380575058816954457046662007076178961426035605196961436468324617312125687369166231286869179324716052205256834 (-187942921000865971119/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1608292158607939054693578407964326940388956037882673002909456138613858055862142130093196673897513029822906950136340589072042220630940825502391731219211917648417363215867010617423294354583649112225907947269723841692179999444329284984712424274460802 (-229789502774306629263/62500000000000000000:ℚ) true)))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1933487549882164581522045988266789076890499675838473415527478930805692890630524808359164203894905451210722407124978951291474683509790455819357126656169866992228003236932822986339960551890641460926448284831381130892125142034309502643488981347709058 (-469864668562157565849/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2673119391029888036320822311180618997775182445207907713367954758479218831403771710952236658853401787965774711417363809407319753810760811987989248019966967774220272907362392612819178058873675069533224341450444046098328259615641688360467740089634946 (-463386141909883084503/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1870102394466601053015184882217157822928318595299474826506339888924544624752601195527517493862963041021780161341215978719792742244366084067620036245381277725702232271492884912241968014369563889745129063279191107186488132359192309841917120235360386 (-235213904948497940529/62500000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2778522961253450276970003026266852425524644023098205417176144149313018339862046825452579545396390512991393337178653179809828256520172809346834548406006763078990152693492912570731406919777245046355618572266415735232790852288541905394218191019020418 (-1834627340601901280433/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910362094420996275445794329016927601861662665529071349585824033072272832312580046018185932095517385901875742191223678714095654744344390154740362958297637186863451353376183039730849167051014374572930053709954063668418603700763716619688557227704592 (-938913127634368841337/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1959339676260822832914964484190274703110608672655076993373954318397890285124288163134181363342367273029308044383553188269455552334825009420272462806247283835916433750723125105466211351845937528629321139923999961251220864887705750059683907541868673 (-3620644149365404737/1000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2686768868667855676759171398077173910153118504287798746894272343506311191846660734313213140494801626266907058949924872037644379198778239339747904366898122426119493214928472089154656933544346058863077929210735730000242690990417107090340276298158210 (-116419271762004498387/31250000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤104) (j : Fin n) :
    Fin 104 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough104 : ∀ j : Fin 40,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h104 : j.val<104
  · let offset : Fin 40 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough104 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 104 18 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 312284214624760074271692279548679794425600356243046120155919568641789653965166499742113926193869671820267066680331633879728219113332747365591456604939448798485945463475069039346971292379524006340186431146762499472745354354518467250016575705178242 (-1869658417727517258381/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2892736645546454311049548372874142614504191440653675510671263097926538331237841586307590331910090821475368612031338279073395371897973441895123536154104512857917160189638159007176451013721446074599967110880213319651968932732176156640232133709406338 (-928046729822633628843/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2015859772207628289303085000616056436616355825363607567739315146275111656083033164990098610542343329156435242295452987635119903003847299422297815772772252339062151787221006868005635386579794018229300569677366220445436401473228102501739754560163970 (-1849965832920156924921/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1797306013899243855793692206174120831637095939189576259079185182888410427482725237423429747309659971459924949950442045768857607801048197256734815718472720934241023063590171292624768873733456070130480278452262380941348446178853972845095296259248386 (-935558777557466750943/250000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 104 18 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 239595459977858456945295307107893592122522429258650026361488342919364008709740539984891772746407277696815216024013382846931562231364621547185927752477157547322343700369242620711271619691919064239858301679379271080771170738406461806197714700566784 (-935625254422849257741/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1132882264742138871675863804562394392819216069019865190679476726490507310730116628540415648031847746758033665592549453150715294145280600512467146783078740006863242571328823316431376519216288004585374886517216486518677778523186156855819329839374466 (-1868197843280744525541/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1194916157451651741842954265145692310466738756078756548100439422080538233855111283344469200345985441816332658876315292685179046452262947290913085484232910135289763709686612184156146908377185892547465425320618937316224899061286202805116075065208962 (-1860012921977142580089/500000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 104 18 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 680654061662354289263073970724913141268814385788987599869388769188132833978130658760854562620617375871346142578241025422949040235302797615095692678707623203986080317272487375083469285388569426263666207133777606909786493994204854503207932350505089 (-232934196685213478217/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 653896934652952388699597189202704235147207559868092684586048704488003165689393862983485378631994739032237338697806847430533376022599148025807146293912479468379374881005339338593261454787328630625631967205034237142051942815339162350265981049143556 (-117519863957457810321/31250000000000000000:ℚ) true))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 104 18 4 :=
  .split 2 true packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 104 18 4 :=
  .split 2 false packedTree0_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 104 18 4 :=
  .leaf (decodeClippedLeaf 16 2150348075322431689366498753783951166655047102170933430423817516066526263510140048061972267739352795264536469498224453921587569703778944031026671030438318143145160869094505996068934261381549131925653916140905024037024781158867982761555693116731522 (-376583337807682036509/100000000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 104 18 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1817429221908940052007468335887496490265480481063768609472495665754234848258570750328096763387017104764423893131707375043071031481734515719571993035333636005650718286191900629747036249597474335330376668852719193936540794404109621793981767866024203 (-233277711209514549033/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1747299630363831929531723855270411801290448448413685966103198089571318611192465886232740550998306651818748221530220516548666488789765563371404595233806547765174764741513467144409247924323027131266541360265655585185186620511350851865248561851191426 (-1871747088189461231889/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1761984707946474749879203244585198454883273023178709501653467655729680807943714226958409775084459639492866345243812273907951053988593176863733099559956428165974145741167557927837484435270445458270794925351905632752591128123681334356882198768435330 (-234162052819646807289/62500000000000000000:ℚ) true))

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 104 18 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1799536516820904669603047873572937504131731997061650824223613975064944968102846505901491411497441309571022326353512319370843754923644972400719361494715124356033351825517017200210091655237341672304551952687133165023269915894517536888908162219692299 (-117354934906963454661/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1426254583182377427103130165370500739608526747174003651939414002192425257499902196298775095551154066010308112668852222760567541889564099160148932721022897294599265323355759581477379264571402878980208529166084678037944895464694109978342013471568002 (-1881976799988779228649/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1822918143852180185112744366588477401229786308624282488212179674771069110359624613858074956981870284814216946406948530941242207342219055238380575058816954457046662007076178961426035605196961436468324617312125687369166231286869179324716052205256834 (-187942921000865971119/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1608292158607939054693578407964326940388956037882673002909456138613858055862142130093196673897513029822906950136340589072042220630940825502391731219211917648417363215867010617423294354583649112225907947269723841692179999444329284984712424274460802 (-229789502774306629263/62500000000000000000:ℚ) true)))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 104 18 4 :=
  .split 2 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 104 18 4 :=
  .split 2 false packedTree5_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 104 18 4 :=
  .split 0 false packedTree4_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 104 18 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1933487549882164581522045988266789076890499675838473415527478930805692890630524808359164203894905451210722407124978951291474683509790455819357126656169866992228003236932822986339960551890641460926448284831381130892125142034309502643488981347709058 (-469864668562157565849/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2673119391029888036320822311180618997775182445207907713367954758479218831403771710952236658853401787965774711417363809407319753810760811987989248019966967774220272907362392612819178058873675069533224341450444046098328259615641688360467740089634946 (-463386141909883084503/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1870102394466601053015184882217157822928318595299474826506339888924544624752601195527517493862963041021780161341215978719792742244366084067620036245381277725702232271492884912241968014369563889745129063279191107186488132359192309841917120235360386 (-235213904948497940529/62500000000000000000:ℚ) true)))

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 104 18 4 :=
  .split 1 false packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 104 18 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2778522961253450276970003026266852425524644023098205417176144149313018339862046825452579545396390512991393337178653179809828256520172809346834548406006763078990152693492912570731406919777245046355618572266415735232790852288541905394218191019020418 (-1834627340601901280433/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910362094420996275445794329016927601861662665529071349585824033072272832312580046018185932095517385901875742191223678714095654744344390154740362958297637186863451353376183039730849167051014374572930053709954063668418603700763716619688557227704592 (-938913127634368841337/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1959339676260822832914964484190274703110608672655076993373954318397890285124288163134181363342367273029308044383553188269455552334825009420272462806247283835916433750723125105466211351845937528629321139923999961251220864887705750059683907541868673 (-3620644149365404737/1000000000000000000:ℚ) true))

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 104 18 4 :=
  .split 0 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 104 18 4 :=
  .leaf (decodeClippedLeaf 16 2686768868667855676759171398077173910153118504287798746894272343506311191846660734313213140494801626266907058949924872037644379198778239339747904366898122426119493214928472089154656933544346058863077929210735730000242690990417107090340276298158210 (-116419271762004498387/31250000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 104 18 4 :=
  .split 1 true packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree16_packet0 from rfl]
  exact packedTree16OK_packet0

private theorem numeric310Collision225S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision225S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision225S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_225 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 225).1 (representativePattern 225).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 225 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,false],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision225S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]]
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

private def supportWords_packet2 : Array ℕ := #[940397932459366477584810821118368993528076093006718136237469699643993696019107140951877136558394965498435964925359874722720986912614196265723273828768783839290863769730170639230955739411251165342760255121440010815777225807606186135020776703957067571660907348715378296141686494867291307395514784312143474112765958693676593759726494018166684621898424240300928343807938422599885087151990598226364991139258681752206865,
  914916521128347991782371967089435469314182617253093384541239043146361882838734898162196316935887520188503720769207145006500730514134080998896098948160980753724475647193160810994917477410572436913766356421749872405750513070339665009932629867550421585916239756808708977932065476406138057629258568902153577816263737133921077863600494009239059810829864549409220419590433291061849100073694810517631248866762296980755556,
  1051704148191351863752973448330957006635394267068729362954212473576378176791318782770256838975166431723373631208117745752438812783638669316295425392107729758574348660022277045171748897774504249304305594228334356612386172025860656845196878161789428806734706145276452267193108924981597691691814741680914363633250101675038054273935756885354901091585481620262446112245069448320563471197271780955667694506950056166947002,
  846216875974078089365058695219692282621865263896683319617070329433098155308675423004539904964902683130489721591421036992659454184678510354952501638818370510155280262669627304778037056793658319175087657185325265611314899324780132171863521592377240439786683986920001117234723987944669599166148294332149592444509095890234070115424926657989965995394901821114749647419198919262594995735651515504200103036594413656727388,
  845666567362557187896771345654899501024240644160140934656774910271433294159766157322762949951220637266384847249182394346628528745096820139763198799430284749032698257450029593336825662845244928854361559153650693546843403976745053279907872161704226900728385916551567565107056086970555028232691069836029642767419427875314015541998839479754702675766260084627804624040894184883912454476385463335390458901358412950864764,
  874573136668888015909419171246367292045286192020194771855972205054151577053133107871477139044204244493867497757178923467346058495129760573281193546419106856480397986673959613618920211988927648239640298245018679499355693273533286808154877244771045546879531128461556812390280746118375843310537835999743046631286051241941843765724069612824447595460497013389031903571593759613893136905786229679863614753014790434611892,
  490869574567745279126178770906438621040276379824655728508959721128260554280769974238159623541528119822662777310334178662215884183688818313080525747065598314519264716027531581778758667912796754836938301937289291965415351638440442039991427750428762087376446448487502135165257181282990423866462262344895506778819863884755736337545747063280855906736493117874937872434642039753086084919227341565188748042830502297294396,
  322377820542251504199328371263141013458448315648100387020258581956197091099067756560911969154537885079732131311519546223523770277913264280781619345040973982681728806800815439245903978950348747039739890204282813055241156066792994269239559230713240440028505857949688220669987121436316696]

private def model_packet2 : ClippedChartReplay 64 123 20 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 123 20 4 :=
  .split 1 false
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1744773963615790512167939422499867851771526300764548654134564888196871297023969969269656158546446634463617861492588456657941681127719052439873448373597261837766077966890064010277212425758518904519571266732493382475149276815563738822178543633395968 (-93762974438877345651/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3196992778450898169560488548991524637955689215084113504564606810293912981898670872122013676696053468872383360231500241705256423276255131499945039089868341408650912270981177067932573691306524259348957583966601514239028616448239641962905498648334465 (-1841095702804301675997/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 754966217354348003101438792330379739305027820453445850883591073707196140073576824402765262323965834195421014796359844143667516797635239842794241483557071876144050044518318018503785384454084554197411178906756792726030119418537185382094478482768128 (-116086523962334147937/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1487716693654271259211474558712425218528750631995904136976852820073975436688372341875942545990714276382282922360053105713824186740685662085298732477005534331879448574060082784417647365033830459173641708692130550765482876947617000061592114782445824 (-232725925720975512021/62500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 539777045359841737940712558551053429915510735673571014266910105584284236566947230485355688422837464541366333761685113506312627421720549921765908737578624579283637636004613289479349532506846582882802205998085110315979284753554831986834326590009474 (-463989028855001282307/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 715880843301150544265865543298261308604462290376082086607217648242348347227718988315436252123570443486197710588490947455909988138002118560840652094937929869573274955098583962678380667921650132358145233955177128069780337253933943396990926484762754 (-1878664258738248721599/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 636846274762519559776655662015889184361437975555445221135475188763682392675539760230940716098089064408288747561199409028926469537056978134420647159019748872871713606407816553916609347120947699314340005338502981437546424882810987943839585624330496 (-1882956812077605775281/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3233944492073300325922857823376001789737543537966761633484245562786028439613269500379787234406454897023895946524642350166727815635778464398536354372388737827592296658545860531932871730583954289635231768809596555573244475140287486327088143828590722 (-1862375536743151537527/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2453167329257383836963938041632756365297962038975472136535931751596985074582093966497182272641373925415174599755425515016054761274687210529277874361779158232940989092439416823422901594134751530710259162815744846455060320971931546733823167322542209 (-923912951663404483029/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3264039246822602589366876522131822325036711288550730413771536885784967981456092949504330743899569820943396530829823798273469540471662997828929166278181086330849825245051753009779078648712796221321622671933643181194114673864455035563631018930557196 (-1879706677825816853817/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3152454843970663394768172002381353493243492788572118067208525915426116937760658914648704642781803098706148255244142936167168439243021500231481744142612303372056384399299590771740607838431308572748078259101431502146583040518131052557647965572366466 (-184867555173380533647/50000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2439906341600925205051075476421360570924253111776152745456181219385904614324484671608431869732616086813930681490683036489005879109000988887289467552245093888421833367525128350019787466741348124306931548483334394213149986033685843938579095269855489 (-185897492258705779893/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3018882350963126196498281082571273973416163453560325364086000537645691796271941012395960643960780958379401554303114879275820956680673528956227623952057401674484563472518052253426870741641555222245844876532308121101319051368302150019385879045021953 (-940831161722839332507/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3153408917020124677790527725710296143656975471315064723271956135713153131096624813197702109408221293864340715599396349276516798479424633904612233773831455601786868276342878290159398736541149909969990959658981949243061119177970881545183283637612674 (-1815996505754864157/500000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2491337518329668837482946084586636995015006859902353667575470418132636461160279674740797298879493128878553473658502957466170681557386445697747878061328858976838061656231373591093117256004420999181974425840506163253796367544448105262871633188262018 (-1882016648867159607/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3199420404549231439325099134995338290353661386860674978665027762357613355345581201920907216244314017425463640744681373827918475929919075557039769638795426275035767171268954609868127996629109900582167655426689216980050136414741544206450717354434690 (-921246849531712869/250000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2885060224165258052195538277976640302475444713817221711135972431047226339231282028405495643320658078675011155943134868907785384790931318934463703496078548562399696921739614534056239656511692452963884521383648271972835340058869249600365127995428994 (-940225839590013423/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1064824341931146646744729527256934587754807110026848328233657346022621556226767720071399714845059966132849357045823875395383103738788788872216284972678899519550600537285162116697385647891745835114783084093273046598285109717367006341810820534431874 (-470659357599896796321/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2164569673808126639406135367357145531968872023531470799661925712349905342768335695949770693314594654691623876233418263455346455369160891161424027261456716901500981206222665274746156087904648811089348197385583697629954551478141219589963855073017986 (-938947294848984486657/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2915833970321734077279877581986711184167018703420122266654432114457099173256844179435116727381812145008498261416054216893776512171482896453459378404987979401431728005773437382243088418641451527878079012913804342788512399017605525526724997626818690 (-938058927975801206241/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1450685406656507780891653066570539276332278032838436235874327857330028747105377525918525719895314880790329981850011477342162897056107572693489308841713950292199235015881101223451620101669453501957557231695647380349423623986655521348430573159805058 (-185804288870212912101/50000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2905685564918067603812432065476019648273940459501704558769393654907288055165463112255480813558460474271482212041322105112271146873729645720646251253027193074698456937451679055299697684483051653151166633475960159506710110570153160035449239410946178 (-1861035482751310557/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2641503938285918145378251933882706163505053592818843897309724702177465790881235933351991936810302906993614714365264254493468462399499486138134862866180963728763582163275052303801017128559166999250284334004281617536046194487007220557947138511224962 (-29409024508426194093/7812500000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2233757225986070238083588827884349346711737443349099863855758559093631600921125534496464618270473620810752575485612779573032106306817658061788657940706011573708698401347570670992028586179322326980785258382954537969462225321831944945502587113730177 (-185762816700923733/50000000000000000:ℚ) true)))))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤123) (j : Fin n) :
    Fin 123 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough123 : ∀ j : Fin 59,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h123 : j.val<123
  · let offset : Fin 59 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough123 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 123 20 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1744773963615790512167939422499867851771526300764548654134564888196871297023969969269656158546446634463617861492588456657941681127719052439873448373597261837766077966890064010277212425758518904519571266732493382475149276815563738822178543633395968 (-93762974438877345651/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3196992778450898169560488548991524637955689215084113504564606810293912981898670872122013676696053468872383360231500241705256423276255131499945039089868341408650912270981177067932573691306524259348957583966601514239028616448239641962905498648334465 (-1841095702804301675997/500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 123 20 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 754966217354348003101438792330379739305027820453445850883591073707196140073576824402765262323965834195421014796359844143667516797635239842794241483557071876144050044518318018503785384454084554197411178906756792726030119418537185382094478482768128 (-116086523962334147937/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1487716693654271259211474558712425218528750631995904136976852820073975436688372341875942545990714276382282922360053105713824186740685662085298732477005534331879448574060082784417647365033830459173641708692130550765482876947617000061592114782445824 (-232725925720975512021/62500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 539777045359841737940712558551053429915510735673571014266910105584284236566947230485355688422837464541366333761685113506312627421720549921765908737578624579283637636004613289479349532506846582882802205998085110315979284753554831986834326590009474 (-463989028855001282307/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 715880843301150544265865543298261308604462290376082086607217648242348347227718988315436252123570443486197710588490947455909988138002118560840652094937929869573274955098583962678380667921650132358145233955177128069780337253933943396990926484762754 (-1878664258738248721599/500000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 123 20 4 :=
  .leaf (decodeClippedLeaf 16 636846274762519559776655662015889184361437975555445221135475188763682392675539760230940716098089064408288747561199409028926469537056978134420647159019748872871713606407816553916609347120947699314340005338502981437546424882810987943839585624330496 (-1882956812077605775281/500000000000000000000:ℚ) true)

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree3_packet2 : ClippedChartTree 123 20 4 :=
  .split 1 true packedTree1_packet2 packedTree2_packet2

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet2,packedTree2OK_packet2⟩

private def packedTree4_packet2 : ClippedChartTree 123 20 4 :=
  .leaf (decodeClippedLeaf 16 3233944492073300325922857823376001789737543537966761633484245562786028439613269500379787234406454897023895946524642350166727815635778464398536354372388737827592296658545860531932871730583954289635231768809596555573244475140287486327088143828590722 (-1862375536743151537527/500000000000000000000:ℚ) true)

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree5_packet2 : ClippedChartTree 123 20 4 :=
  .split 0 false packedTree3_packet2 packedTree4_packet2

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet2,packedTree4OK_packet2⟩

private def packedTree6_packet2 : ClippedChartTree 123 20 4 :=
  .split 2 false packedTree0_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 123 20 4 :=
  .leaf (decodeClippedLeaf 16 2453167329257383836963938041632756365297962038975472136535931751596985074582093966497182272641373925415174599755425515016054761274687210529277874361779158232940989092439416823422901594134751530710259162815744846455060320971931546733823167322542209 (-923912951663404483029/250000000000000000000:ℚ) true)

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 123 20 4 :=
  .split 0 true packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 123 20 4 :=
  .leaf (decodeClippedLeaf 16 3264039246822602589366876522131822325036711288550730413771536885784967981456092949504330743899569820943396530829823798273469540471662997828929166278181086330849825245051753009779078648712796221321622671933643181194114673864455035563631018930557196 (-1879706677825816853817/500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree10_packet2 : ClippedChartTree 123 20 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3152454843970663394768172002381353493243492788572118067208525915426116937760658914648704642781803098706148255244142936167168439243021500231481744142612303372056384399299590771740607838431308572748078259101431502146583040518131052557647965572366466 (-184867555173380533647/50000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2439906341600925205051075476421360570924253111776152745456181219385904614324484671608431869732616086813930681490683036489005879109000988887289467552245093888421833367525128350019787466741348124306931548483334394213149986033685843938579095269855489 (-185897492258705779893/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3018882350963126196498281082571273973416163453560325364086000537645691796271941012395960643960780958379401554303114879275820956680673528956227623952057401674484563472518052253426870741641555222245844876532308121101319051368302150019385879045021953 (-940831161722839332507/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3153408917020124677790527725710296143656975471315064723271956135713153131096624813197702109408221293864340715599396349276516798479424633904612233773831455601786868276342878290159398736541149909969990959658981949243061119177970881545183283637612674 (-1815996505754864157/500000000000000000:ℚ) true)))

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree11_packet2 : ClippedChartTree 123 20 4 :=
  .split 2 false packedTree9_packet2 packedTree10_packet2

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet2,packedTree10OK_packet2⟩

private def packedTree12_packet2 : ClippedChartTree 123 20 4 :=
  .leaf (decodeClippedLeaf 16 2491337518329668837482946084586636995015006859902353667575470418132636461160279674740797298879493128878553473658502957466170681557386445697747878061328858976838061656231373591093117256004420999181974425840506163253796367544448105262871633188262018 (-1882016648867159607/500000000000000000:ℚ) true)

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree13_packet2 : ClippedChartTree 123 20 4 :=
  .leaf (decodeClippedLeaf 16 3199420404549231439325099134995338290353661386860674978665027762357613355345581201920907216244314017425463640744681373827918475929919075557039769638795426275035767171268954609868127996629109900582167655426689216980050136414741544206450717354434690 (-921246849531712869/250000000000000000:ℚ) true)

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree14_packet2 : ClippedChartTree 123 20 4 :=
  .leaf (decodeClippedLeaf 16 2885060224165258052195538277976640302475444713817221711135972431047226339231282028405495643320658078675011155943134868907785384790931318934463703496078548562399696921739614534056239656511692452963884521383648271972835340058869249600365127995428994 (-940225839590013423/250000000000000000:ℚ) true)

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree15_packet2 : ClippedChartTree 123 20 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1064824341931146646744729527256934587754807110026848328233657346022621556226767720071399714845059966132849357045823875395383103738788788872216284972678899519550600537285162116697385647891745835114783084093273046598285109717367006341810820534431874 (-470659357599896796321/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2164569673808126639406135367357145531968872023531470799661925712349905342768335695949770693314594654691623876233418263455346455369160891161424027261456716901500981206222665274746156087904648811089348197385583697629954551478141219589963855073017986 (-938947294848984486657/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2915833970321734077279877581986711184167018703420122266654432114457099173256844179435116727381812145008498261416054216893776512171482896453459378404987979401431728005773437382243088418641451527878079012913804342788512399017605525526724997626818690 (-938058927975801206241/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1450685406656507780891653066570539276332278032838436235874327857330028747105377525918525719895314880790329981850011477342162897056107572693489308841713950292199235015881101223451620101669453501957557231695647380349423623986655521348430573159805058 (-185804288870212912101/50000000000000000000:ℚ) true))))

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16_packet2 : ClippedChartTree 123 20 4 :=
  .split 2 false packedTree14_packet2 packedTree15_packet2

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet2,packedTree15OK_packet2⟩

private def packedTree17_packet1 : ClippedChartTree 123 20 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2905685564918067603812432065476019648273940459501704558769393654907288055165463112255480813558460474271482212041322105112271146873729645720646251253027193074698456937451679055299697684483051653151166633475960159506710110570153160035449239410946178 (-1861035482751310557/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2641503938285918145378251933882706163505053592818843897309724702177465790881235933351991936810302906993614714365264254493468462399499486138134862866180963728763582163275052303801017128559166999250284334004281617536046194487007220557947138511224962 (-29409024508426194093/7812500000000000000:ℚ) true))

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 123 20 4 :=
  .split 0 false packedTree16_packet2 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet2,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 123 20 4 :=
  .split 2 false packedTree13_packet2 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet2,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 123 20 4 :=
  .leaf (decodeClippedLeaf 16 2233757225986070238083588827884349346711737443349099863855758559093631600921125534496464618270473620810752575485612779573032106306817658061788657940706011573708698401347570670992028586179322326980785258382954537969462225321831944945502587113730177 (-185762816700923733/50000000000000000:ℚ) true)

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 123 20 4 :=
  .split 0 true packedTree19_packet1 packedTree20_packet1

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet1 : ClippedChartTree 123 20 4 :=
  .split 1 true packedTree12_packet2 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet2,packedTree21OK_packet1⟩

private def packedTree23 : ClippedChartTree 123 20 4 :=
  .split 2 true packedTree11_packet2 packedTree22_packet1

private theorem packedTree23OK : packedTree23.check model_packet2 ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet2,packedTree22OK_packet1⟩

private def packedTree24 : ClippedChartTree 123 20 4 :=
  .split 1 false packedTree8_packet2 packedTree23

private theorem packedTree24OK : packedTree24.check model_packet2 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet2,packedTree23OK⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet2=packedTree24 from rfl]
  exact packedTree24OK

private theorem numeric310Collision79S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision79S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision79S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_79 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 79).1 (representativePattern 79).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 79 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,true],![true,false,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision79S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]]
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

private def supportWords_packet1 : Array ℕ := #[1172662667308448790918531297761443462204950232022299823630356109986143875473416423455725407491428183676725920509988468994282040097795348960900621489222233966148379143735955314237455267432474020764920987609122424948857113424041651532637492410235254579148217765840258924928235616944418310044459196188380025402671429568793027324289764213278184514377437556594248716556617345728780433674010737781015805921206620737385574,
  629114142967903524133901366624317738718224047683184738973318777853710022784671962497358989687389452212104117052982343730650205991466025238914058658996454336908878001280620980525750138467969906701699183379113313705038395698915190426740423262640163143648744080969722119025646112262734014494944316591324967295270092603922888526508524242188916649339632948324906056281375343010213024044486012641440499766948474303676649,
  1129075714239141848145865327053306394913956738856005515778189683345003182853333529683765342869371291118122351411156932713059387031346745417773539375032307749443868326006874148349942041111280581185750604733137074850077561003895769701005986175779090777104175365316007781819223320430348449901249019234061743899663899933026544015104799087613728301971212937992473461728845103008227059201545431033519977256577326838378675,
  554620164139669588019705773870751371540342969325475243043476462814651801721360403607515097406030112806428935357682717940205047454418904604130895197520288678633455499128453109675029439208590065917450114484425161722452058872077164229827497074913377769021679451082593692566111093359159259555420058291708566831488136991864246576025512365338683666275872536719177110743100796374484215886760480839026791065560180157962255,
  422629948514665175047860923145200082358482357795062017387272150329852798663424103794526440628825016135795305696576502114368985731065485884319058912909585446986244015731291754964602950320871159976270587152960148877967950251035600235133463995017433616828139842464512344318804563558291717145342871708540122946233840108419981999645177239229720662792566575747573030030077123796649678773893916762118450745013653106733597,
  1193343443876917551615010041033167231291556682000617733944620871053670772894772898064727038425423341831003755315118931315622117755101628573791916631372806034403900475833888234930714876879277384884405584030537284627575027831517276801712865415735356261065672224062795430113641115244704267929385866801545175390713750139374232490533910871462147294252428720415030997337697579475682499826757446022013114371547350322203609,
  734496071402664145416170695577038283214793682278243321619376043164850871870474296389427496585601888010950891657823509001628980097889013188691900887810443507290475047187600713294956194780847560205915769199733568735321793328140571604587671101362585987180009062660544448644244780333854604842193763232912983117758712177761887907267920514034252365770997526688658412231296684877293260807901671924569386164472974507815394,
  299894726353244386910091685187518140795339358998127317139152783909202559501682]

private def model_packet1 : ClippedChartReplay 64 115 23 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 115 23 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1809993552314474562288883749151489645299677431470199819176324539188860652008167302083598763652855206838295497977652726922282691272638976835686055915131423177355121422631376320042831817216261059473946893945286211831700827624861892253214000926458112 (-1878381821347711379301/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 790988524371305037715608624393168834299168869503801786813278274410470438025607166783700548456256103699927777713272056466002658117518683917152817604751852764083563800611105906559814177370839445201438176291987108770814325877123658308205885975167106 (-931031488176961697847/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 707133840946437464703654317306530756281813105490660169280400313279387439471318831582558003162511226223648479815980962256461739859859718673386431548786085847764646387568416444948003352596547205402168025916597351712331658010830956865433335729983744 (-468578736303878753877/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 881198606958648026237538209822402018296651412578701738998345611478098818952516689650533187856839939963577096975705598903898390105552955794486822187250185882036244724856256003533321388496431171416056758899678761736110883553318217369283713092755586 (-116883561556897516371/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1510779636480131315907720741714388261523782088425166016952574464565911147740930178512062663306014417349661978731689297756365909264133998469181330468093510363081729894390700816595710453428504507573635708321569291459649309373726726305919514140405890 (-442208844961620638547/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1039409048638636769601753429025636739394033470944838677322389535672602513741332641394859453880185736119084115076122908412600991918909778080701780346394961347769278536479693889658858368103412584566229796641985090713615816631059884439646821849538689 (-45752336628215106783/12500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3248987376352288408999996435631611829562323475958394456942417161588803585395128573747736412107354092896877978491551764126001667338229149765429320234594351448602430587017492556811473470420045076227215879100839252144355844992092204980502042093203586 (-1881712082087837762799/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2444422879501946414351625068536033239361225144851139158074840218903414005657844396349036828712398498663773988278936127416828595116312496938547843670190904403921097575609412201448703078405629554185579334217925304192631583585590316157203244519055628 (-1876531331109637096689/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2156887105351125173549007939296591234876128891127699793939596025744993677309978435196757952519382899509074345846401795092064783743823586303191486589626664743406406172016243145843045727106603613196616089194787469116295093884019104460635736597778693 (-929326413837707187759/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2570802903113298447845189505616848949108521098468027441931154921695496335409725231271350443201214124332486713203114248453356983378605754432658943111673892607209688303903830412314908124623874005158564237101969401246835692870379652081119204696068365 (-46513739551325667699/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2278314226820073444189074495608365208747298831586159168910154652323100846450948337796243291873649982137114075219623556815838560031701434589380047403953322366636570329467891752270322059179378661733630678505037624524449288467164172421217096206704770 (-23536205814096029703/6250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1439196131272410393165558566268779576222727107187096944993505493526635295310086566306488602233927829892116033441015741861044620298191995618446694091210137868417839745539358305509416848578460673319330365364219510650802746868759853476763998129291534 (-1873096905056652150573/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1755741180354269535258728023202875204260292832547081643372341071475620128899430620412475373603828794634338918541257477421686394013106941899936514408972164079175828446348687471240477024435504104220868269184002943613879060531233901451822593301061761 (-234580450567950225699/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1670998739367231296218948501599080453056416373744360262965026635332049811316374593475198948649498833157085656251433067631427747769752890543731989035938653634130510792840738365979147210217101557065692415193943564825971516092425442853380490817024268 (-1867201772085312687849/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2135798728299200932686006498763309614377944496977078751781278028154928177502628604591512442623738529716109248782048417782684284546476768946354701603137811044141237966540408066139830374957124845950378439125891484354376724944700199572985767795273989 (-1867327083316119525411/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3140734297882857583535412482535641398287664651970135987317515484383382489707360188916662562899142791401925985275366446426013421216869089953678982816105035725778179325685312485966190232611984280815852391963267972355564515624006518800836894074458242 (-1808697340501896822027/500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1581541647519108033054051063114703589718737521729006488786888371204259833126900174146871259314878507557775972987982160266347701692043807067211370793064584478380306810425918679694745916912399715252194765941363172541712843701903570031241443953344641 (-117255009349056674523/31250000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1835699633548893621314423548722505694024357525155752582663815251074322250087681389590282656257492428832834873443179561700046630391832158267117753015415633499527125519409430965313559680666912857258526637308781976252436726832604532520746838142918786 (-935229191908175627709/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2205155299014859872844254503039220811698489144600123161321248685543071352693235075935770124963480276357374731939239659768355106512246725968580680730333720123247339756964325020122404577574200342127058051464407483478607388046988457823357011332460674 (-1873210201230946534071/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1528745559492271021948452399059548036897285680144758728683876164059262986053326730062944894798668583173524675704747047086181451284635491744394609847179905446869463113293434497961740769990933669739306817383728580415660050451236107782026101622812802 (-941438226391007066079/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3080662963311915273681681478189325051816205243177421245402810326055512829911867311965681546431467799966382101342568870809581701513969319992536745430530992852047913467281588357708249582479186774441242720009036302978248803742573714828989201989709953 (-1774103283521870529/500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1617259960799946534755484185322005452195761388143295607248450773842339449871009377301120050350007908527330291629577057614778198800857349112654986320134772748964465984691958090403975571929417691710406721150920458263488884178175316333737421405679880 (-933493750807358252751/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1167844018854159644611870639078898646542452287361480825056759207662540936555219471244322855457976450420424365606818594717292015231444276872304269916536115409631772758913830999130950014135210993429399279341155839703159820554442596235272731041521928 (-117266212693642814907/31250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1391577548077254494482080010276878548482944012983478827356219358747698042686587800487073814546071296203145597957312042928707373411977190260521526359004093415868212451132958126396314917503867777522176627615176437424890206928520983344218144922976386 (-116128729246393937667/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2089150132828577565100635979570394054000565845512045471848467207996523555378395495232549790423389549264503274318109367050856554085964246007944957822170016213898935488229733796983998443329696946546979197918913590828574395890871197164705610164007176 (-23149925912773964469/6250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2132898923428840671678323098580831268580150908882803837634827553166616604847417076202491974471960776620710049306513551410654735987613190556504319110520500209404245795884086546592305873391315550941155557982332703461580342640078981146825788839506049 (-897842726591266830933/250000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤115) (j : Fin n) :
    Fin 115 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough115 : ∀ j : Fin 51,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h115 : j.val<115
  · let offset : Fin 51 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough115 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 115 23 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1809993552314474562288883749151489645299677431470199819176324539188860652008167302083598763652855206838295497977652726922282691272638976835686055915131423177355121422631376320042831817216261059473946893945286211831700827624861892253214000926458112 (-1878381821347711379301/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 790988524371305037715608624393168834299168869503801786813278274410470438025607166783700548456256103699927777713272056466002658117518683917152817604751852764083563800611105906559814177370839445201438176291987108770814325877123658308205885975167106 (-931031488176961697847/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 707133840946437464703654317306530756281813105490660169280400313279387439471318831582558003162511226223648479815980962256461739859859718673386431548786085847764646387568416444948003352596547205402168025916597351712331658010830956865433335729983744 (-468578736303878753877/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 881198606958648026237538209822402018296651412578701738998345611478098818952516689650533187856839939963577096975705598903898390105552955794486822187250185882036244724856256003533321388496431171416056758899678761736110883553318217369283713092755586 (-116883561556897516371/31250000000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 115 23 4 :=
  .leaf (decodeClippedLeaf 16 1510779636480131315907720741714388261523782088425166016952574464565911147740930178512062663306014417349661978731689297756365909264133998469181330468093510363081729894390700816595710453428504507573635708321569291459649309373726726305919514140405890 (-442208844961620638547/125000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 115 23 4 :=
  .split 2 true packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 115 23 4 :=
  .leaf (decodeClippedLeaf 16 1039409048638636769601753429025636739394033470944838677322389535672602513741332641394859453880185736119084115076122908412600991918909778080701780346394961347769278536479693889658858368103412584566229796641985090713615816631059884439646821849538689 (-45752336628215106783/12500000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 115 23 4 :=
  .split 1 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 115 23 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3248987376352288408999996435631611829562323475958394456942417161588803585395128573747736412107354092896877978491551764126001667338229149765429320234594351448602430587017492556811473470420045076227215879100839252144355844992092204980502042093203586 (-1881712082087837762799/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2444422879501946414351625068536033239361225144851139158074840218903414005657844396349036828712398498663773988278936127416828595116312496938547843670190904403921097575609412201448703078405629554185579334217925304192631583585590316157203244519055628 (-1876531331109637096689/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2156887105351125173549007939296591234876128891127699793939596025744993677309978435196757952519382899509074345846401795092064783743823586303191486589626664743406406172016243145843045727106603613196616089194787469116295093884019104460635736597778693 (-929326413837707187759/250000000000000000000:ℚ) true))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 115 23 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2570802903113298447845189505616848949108521098468027441931154921695496335409725231271350443201214124332486713203114248453356983378605754432658943111673892607209688303903830412314908124623874005158564237101969401246835692870379652081119204696068365 (-46513739551325667699/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2278314226820073444189074495608365208747298831586159168910154652323100846450948337796243291873649982137114075219623556815838560031701434589380047403953322366636570329467891752270322059179378661733630678505037624524449288467164172421217096206704770 (-23536205814096029703/6250000000000000000:ℚ) true))

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 115 23 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1439196131272410393165558566268779576222727107187096944993505493526635295310086566306488602233927829892116033441015741861044620298191995618446694091210137868417839745539358305509416848578460673319330365364219510650802746868759853476763998129291534 (-1873096905056652150573/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1755741180354269535258728023202875204260292832547081643372341071475620128899430620412475373603828794634338918541257477421686394013106941899936514408972164079175828446348687471240477024435504104220868269184002943613879060531233901451822593301061761 (-234580450567950225699/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1670998739367231296218948501599080453056416373744360262965026635332049811316374593475198948649498833157085656251433067631427747769752890543731989035938653634130510792840738365979147210217101557065692415193943564825971516092425442853380490817024268 (-1867201772085312687849/500000000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 115 23 4 :=
  .split 0 true packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 115 23 4 :=
  .leaf (decodeClippedLeaf 16 2135798728299200932686006498763309614377944496977078751781278028154928177502628604591512442623738529716109248782048417782684284546476768946354701603137811044141237966540408066139830374957124845950378439125891484354376724944700199572985767795273989 (-1867327083316119525411/500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 115 23 4 :=
  .split 1 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 115 23 4 :=
  .split 2 false packedTree5_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 115 23 4 :=
  .leaf (decodeClippedLeaf 16 3140734297882857583535412482535641398287664651970135987317515484383382489707360188916662562899142791401925985275366446426013421216869089953678982816105035725778179325685312485966190232611984280815852391963267972355564515624006518800836894074458242 (-1808697340501896822027/500000000000000000000:ℚ) true)

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 115 23 4 :=
  .split 2 true packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 115 23 4 :=
  .split 0 false packedTree4_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 115 23 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1581541647519108033054051063114703589718737521729006488786888371204259833126900174146871259314878507557775972987982160266347701692043807067211370793064584478380306810425918679694745916912399715252194765941363172541712843701903570031241443953344641 (-117255009349056674523/31250000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1835699633548893621314423548722505694024357525155752582663815251074322250087681389590282656257492428832834873443179561700046630391832158267117753015415633499527125519409430965313559680666912857258526637308781976252436726832604532520746838142918786 (-935229191908175627709/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2205155299014859872844254503039220811698489144600123161321248685543071352693235075935770124963480276357374731939239659768355106512246725968580680730333720123247339756964325020122404577574200342127058051464407483478607388046988457823357011332460674 (-1873210201230946534071/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1528745559492271021948452399059548036897285680144758728683876164059262986053326730062944894798668583173524675704747047086181451284635491744394609847179905446869463113293434497961740769990933669739306817383728580415660050451236107782026101622812802 (-941438226391007066079/250000000000000000000:ℚ) true)))

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 115 23 4 :=
  .leaf (decodeClippedLeaf 16 3080662963311915273681681478189325051816205243177421245402810326055512829911867311965681546431467799966382101342568870809581701513969319992536745430530992852047913467281588357708249582479186774441242720009036302978248803742573714828989201989709953 (-1774103283521870529/500000000000000000:ℚ) true)

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 115 23 4 :=
  .split 2 true packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet0 : ClippedChartTree 115 23 4 :=
  .split 1 false packedTree14_packet1 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 115 23 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1617259960799946534755484185322005452195761388143295607248450773842339449871009377301120050350007908527330291629577057614778198800857349112654986320134772748964465984691958090403975571929417691710406721150920458263488884178175316333737421405679880 (-933493750807358252751/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1167844018854159644611870639078898646542452287361480825056759207662540936555219471244322855457976450420424365606818594717292015231444276872304269916536115409631772758913830999130950014135210993429399279341155839703159820554442596235272731041521928 (-117266212693642814907/31250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1391577548077254494482080010276878548482944012983478827356219358747698042686587800487073814546071296203145597957312042928707373411977190260521526359004093415868212451132958126396314917503867777522176627615176437424890206928520983344218144922976386 (-116128729246393937667/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2089150132828577565100635979570394054000565845512045471848467207996523555378395495232549790423389549264503274318109367050856554085964246007944957822170016213898935488229733796983998443329696946546979197918913590828574395890871197164705610164007176 (-23149925912773964469/6250000000000000000:ℚ) true)))

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 115 23 4 :=
  .leaf (decodeClippedLeaf 16 2132898923428840671678323098580831268580150908882803837634827553166616604847417076202491974471960776620710049306513551410654735987613190556504319110520500209404245795884086546592305873391315550941155557982332703461580342640078981146825788839506049 (-897842726591266830933/250000000000000000000:ℚ) true)

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 115 23 4 :=
  .split 2 true packedTree19_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 115 23 4 :=
  .split 0 true packedTree18_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree21OK_packet0⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree22_packet0 from rfl]
  exact packedTree22OK_packet0

private theorem numeric310Collision236S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision236S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision236S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_236 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 236).1 (representativePattern 236).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 236 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![false,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision236S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,true]]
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
      (representativePattern 225).1 (representativePattern 225).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 79).1 (representativePattern 79).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 236).1 (representativePattern 236).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.exclude_collision310_225, @HlawkaSchatten.MiddlePrimal.exclude_collision310_79, @HlawkaSchatten.MiddlePrimal.exclude_collision310_236⟩

#print axioms solution
