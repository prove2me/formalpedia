-- Prove2me | solution 1 for Hlawka310.collision_cases_114
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:24:50.487903+00:00
-- url     : https://prove2.me/submissions/e8b3f0da-cc0a-442a-a926-d3cf15bce9aa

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

private def supportWords : Array ℕ := #[781223007074712913070719586068814863034440326592600849386601830981909239952903423660181014060113553608798786327807270500665420294159025055713164708457643077229938750648350918788627175077120267725393058188544451373581755335088086196887043374378896880620636822085932256990576506417048002538062493631234956397305139918735781611601194807076514302208237169331322175591280172578918275911351832037716676846273986114282554,
  693234119874336768860879821236446180486058617106581925309690768921203119080224802227900562505540936171907624907240781689417113494418434681362767400966610627938275586975103995169229408002091546204077609040345463224872994455197035220588728641388092171765968406061631212705889305198140528657053757720338701807742359880995904967920796278963211689247910889297627671682353463205737157038902785329014509319945483176577803,
  1091361618266428977673015282492417911793166457285886208475770236166966541432327390047263672291177027661502361181262715209752487037143917977111594629799836241302326992356318370245952317480900969322121747771464768568519745898830273671869159719222789594480454252858517457780467373958959445299211753907314478281164041744452431646169641452596898338929291179607111362610011971076321388889806459690615945713273010703602995,
  622918223905816940930107798877713758246771037780156461033485534080358204511489086751452971696955926176677226031011200703703892104213071362795986927309857089736254912055017651758748070785218717281527567376503713348567789802267261946093009163549685590404695449619926067509085070482003683365012593139579152181806557310212542615415307817934070171325910490855428106063258029453334690818123905861254173417610939111486594,
  739282059521102757467533172436243037420025664997987139601631712859340392673769522270449218085232109934511181630742707732137849643624105677904592598112183405346284261774502487715975793302539467847829407620246110735556521583034306177634650429027958989988088512959522375334265097609657291945445445634152331942328043686634665610879550487083269036461869832623649086969019826910381806872513947909784435811910493200231119,
  232892178621526993060028470237948126675706068449715001759213123900530269290274970910100197639512407589448252422891046036846511561205785926890552201974260020649804390843644685198632028810829992130316540211688986346939676343906548606100498671851151739547749168232964793364214703506209006270332837572271514313046080687281398569064946856485980765857829137216756275197814641253080354075477301847598682098898481990007465,
  869038263702351273955295304202951594613538477698662433805740558482026904161351946026265239080903644979954889824969311434772976196999588892774322279979964669253169854211832607785138226969321884590930237749454435546112575296258930450222394536411124857716457311335920101023044687057960798592635962781519639080483237679972123568103307507273257768959419306359670675170779702620284073349326402962850312319977169264150568,
  704112671349437358568648844937314375357843073374263649734506546456381246711001728188909951871783535963516235842984306992176432234064588553827709522372056502319594207258802206403188967764506122704729621943795377518321938433191234968456919499018223700773735291452849365517787329593542081493568011559350989485810277044359843730152252888310189109430652987756864692988808045608223683775972086722395423508833772190562700,
  676239900008676287769874473244963116753560512125213413530596307647986741345636941876779195310584357549661466675344719551494745388760602528629366353646298976880919983368187784617300334179539852429796911730373414418840990999680847242840008468490085485470622799349084187541102604649142948571975454667806613897200507333444421918135868436045527248158082064691242447837592244414538426620254130135053921136298313252291844,
  775987178086118005612556969908385905992766447296556682284755500196996764014238003580394744219352828475574543212350977877591519181953278148540097742373300217653840080034113696463703322226317342220441486730808646392671628978542619013969411917339171975239546442772703980615421278781034459667007303720735690109660898375876794138716250966357274015415237975143936100966878256439380713022794386110943019717437029531745171,
  1205566347400766501774341501794251631259890305318174871739276892470036920960597841917324101287279734353636794581991936263177475254148928353986797805106652575652434624361530213631320622520025093231422144719239906716186449865084406364021614364193235218696904262077984805984689998187010157363625440356316825634625056155735021510499482746956603571372132225940204573187897300346052942700054115244021669064794839361379724,
  681379006818103822929267545494044210597118181234245255020610382609827775656983762966015718069081551133180732639976950736514380019641982431018006970919456995924351402965834348636364363492533516591890390630016539343685571824999652450349808344282182872339267789321015243465059522192210985143021213495185136210504769029588448579662861273456949992128841995735186029419209560328858458651445334657094438942344848058087976,
  909377655403089413935340603429523798065046603168286251470411768868648411990763501112769362053534709262810862619458255459311999995100762224674379093892824282386635849721314839288823651024000187560138683354741362933500102753122133366517222531089628503581288296695678518092735007070259356688306879704141942620341742045898358667426710268506235488698946272216810733702780354475248920071700642857283379066754584503526511,
  905536749455227434057895083197044769960810828392261991641231602711263031419517494620692694738986338595417303725771090606184734037431688494439864436566342656014074066325922895722552195687118931958050451409301066458005658529949981055657910398639700043739513254218738986734749806358667841599729718191270999744137688105983318004930363665597133339656819543976985900322712149863114789478552709025218068322693132986953113,
  706256904729881949322447168956002686925883928204214624613596408923551446688810472101802440880078267332802421766613223571156953092185239419854362216677323073022886222409533740418867736202358843266325727319023708697444564752686297569576290136677022781021516742869569203459318433495900427487906837596288438956533959598485905450328063908790594971153400577097494947053615960500074112190458921434289161577443769206572685,
  471796307391931999312544722532870320723371762871905382115100597989944203913466696064666683457962540930281333776460750538783837431697096281307571696858599502828761426566547633173566782369732698900554995726759239895309683217682575243550518850746591989869245318477906111774975828704535074164438775769649878562271827236950579368484596391349676192168129498078382204719736200624515743621445786798264863733043814336420141,
  880365050827734818956054015125720979620625533713092173663698176827090537948386753729770666436140279217226919819425400421155883130451556508161035551622441310875976642950391250916497769278161615457472437796311616539222190178599285088103456436843091262017688749980916674412234260117074100825836360739814009149542619583218296689176609178931691431235839496543856995424575157647954056407674802851627506998059983115146597,
  851779376200699723141589354730766496065475177183004438932751048312829459847832600420577563409147596424166489652378676683827012559233787919628020009466198223203876929151901091796728237530310049518881270306307487622151254353119135662236226058464958687925963292936786823315083726085797064602477161304587622901872796433526240501971363938655134315603336293308950576286186698005489160924441953336908630119344686368089833,
  890089263059380769128947802945511974858192809441445078101338052942049382108313890695685697896175686399861900986095090603674868347835090472843067969837251963936222181525136143175687320800253745261462270415062813494482181583478760284220459018500611536703246775391924714072034838760609861304482224699944414386813418878429609423425027892807835451306069292952343475105548994788504037540998523850447158053333977213306407,
  330869017209158197290839409581862035276279072112343041499279756266561988878166211602160717429979231890974346862114042092972422104763178943610514666989000002387640602679637762118542346883991181206076625190718709462821600246659373948795798167690745293119160505794418532745194248756042455588735618944598034673332809613529858904031574915516205343135464948104181485709869800640997138793887850861382278291563919990369282,
  621503297770683665641175902011124344054651280997162731851663276451651354142545049046263115237718089821580320123173512543204720024316708205190539611666559228044039574373409065813802015210504122481051553979388574064597086448175808400616064315801823134771101927979823336988959063508867388450788417807948315996088512303827620575768464134590835475694236834278733123463009622241810096582789311436020337094298204343600973,
  881976625708720401278085351382131540111507796681159700229525173114783126178583387175006568498939553573583619478061662631094642877551159381946115280761124644629153931268376069811822193610218986387921612478498816963160169898976145420527762496204245648647879028832381080834421231225646574823131493000161671983879968180256222098544611507670006507938879922725969554068665503663029682078216185864633784206414561210396600,
  775278611344306558259850471474295546196867037888723354733306429502337062910791084815660058696502493412047808131678492552073542054883935402398633766503495887976453858520951591350737236057293413739621372409202632707721070887263229671437792101927331356111048049271372466178907799684663166635709240328436345643638229894069887726876091740018529559798079039472755808002463625523747435925153917412510768653214166136307227,
  724227963789977741400080865532720932709158177162562033829069309338871068267721710412126947676143867425143061178775400107259266052711253285673932811833982929295844071107111176406640934496333392826350343742678390503755185284617829100097247973854360115305210044807936065435547422363980975275052518488146081989190477956778722648530236466542614565346140229717091454838871874232994503778529576926295586466946487514765555,
  835870530696731843125624853816505860391983686484781506129017253718053390579481776926652298840289442526727907342952532975573052143697027395483736476475984707516670740578229378367655915417829736098913835966438086064978721547602971713942205692459425702987038997644672931780139942609618922161311560067323432336625370396359580078533151643608795037709760056525728436579801741401547515889600465003909753799334854356723920,
  1052038263504993731988386187820757124045798559035553061240377467131418401104595830349027480114101757251906634629901377894001111210344452416143358373952604628452017830396380178774568958860433290962423350099979546836446764638331420100278714142649643754422284919223251983696384903534188754658510654839762198067279712484730923009564217837775045199702857649687878569579933281509851624699847000425251932349617484469946245,
  552492250169202745896540686792117049741250001433274819483957840286508067411821205436062105984662387193582460881554111067990855142914339987731847370853916360019334073979524773500440752369599287155680954872652088297493164811727435480029244838284379785977493244665689695877799416840843979538228563308636169544698858220956150525424119807683194167917759576741025978312693886248697833017139712886312113832688102617674807,
  885665701455451511033907414078378805829612428714383061594392515631665472029865501467712127372840411777226775334461454523667568310947210223808213992446433461389348976312727728760457344896024103995626294167328489557130602939533197733272149318404769665147551783169247346340487341667097538475274606581120204627514380553783510298157925417911648919363150846753663265766922476984449456607381117028969210865323987734159757,
  17269922360283160952734263681101705269136343674267258792063171151376784952297483849282431959129021162745]

private def model : ClippedChartReplay 128 452 31 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 452 31 4 :=
  .split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2899043128571801129210797335373603729194018882357703737619228229584903834971139412948779682706561315745103077590491704957019360972241557002414125423555225500325437971335754278647632673429923722870286211028282741051816853929179698174342904037769472 (-46461239989115513301/12500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2101732441641039661482309915199653844936651280978038846279312754263860180277444066578636239138915306236574205191428806789949017459810705940523781795727878295651793497877460752274730994050226533554422198838293519366340928053642602478952032361963778 (-940102691001827291661/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2900433748191164439479050171107737678174156105380953033912825498154669555920283144548799704359238148400835641578656368922223663527486420091866740189446716302123535151108421580659189315364975062739274975406546980477207785124723791929385655839129860 (-372272753985207590697/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2554643621308498534570263036080675794855269500508233592712803066227512469430056444944853229550103041833985687113703258454075305099813726021738102483698060870008067270966118775607668451860910734423088061296806713756071605113088205592084425457172741 (-1872686413079435923653/500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3089373005071002835410716612318854069427336018051499555906875764177962648825435616330240327085022598660322659454173258134679986143669672388892345751571262664916445224650008097849810485711433975995481256606489181871894789728334936455224035712704641 (-1779119241727894875363/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2206158809140077023856652541123080022927228837604154711317283648138547032693601199655084614453089313997192200088003205661834029621966639859862525091809964193931813951728861577848141734137721245516603219581270345744928468674250247208320939589075202 (-470700751773195891291/125000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2690624465685149161755250174245296498045627218697887197866749637538805356479484297551297678684245012887588512817862791875099791122855467279068383503348178885106812433060138603198171775864823346580135151574651299240494005583550630764783088061378816 (-234931451558289239439/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251891531060190185970816268221235402756084908587358678085476616746463607855321309622516976446716507395521391606576972223848010831988485992324086823940734445477600989739613224462238771641144759371603629650768903122440513338288426301186837328728193 (-1872710961887873576469/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3108636872720660657677680752973103312961155455892863521299549299030094257120778489852099454448746275125202701524099523175891522132711897668657701486792348143106556604470811840146565962980052248071913659670176335780993921321393477118513568733503750 (-1881666509948999289279/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3216608331768027910596026817086964584204166663768119998089121351235238558042012836786095325654913589954323281713138811566667846430693073040313864202981874406851971865911466110025296501600886122956273803343409426717372241535467100668980052306592005 (-926195995754487807/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3170361015322221299140825957181263036539156535767937002346026540698596945433811306395881964902299137694117319022357807953405541205324823891627284555403422232486867523018092795485914777607900337013571572167582269969958597155166869174248502368043269 (-1881978577163774350557/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2947778057198905921280004137594953538333100280797154924214376410169831349941379670460263304246181137849313333065532487540572471171428349268817944411479356588134692108745828684084306630943178991961795072839072488579481075906115743177935084950278405 (-935580827843142413343/250000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3258840617929574617228782318034568001107214588364054679635594849506450350687784301211177245149155313527936378527179220111018454020388444878040204690889878119869352570953556612175176895348524625901698121861373409064243511465269578019557384046706818 (-939563299264300221069/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3225628279916655075518694808082873451110808778257117678056725198700313353527432539631002307951434670221471006794338565263522218186433369615143075736975576266867253271148688501125933026969316598793145154986382373497856165189563031051862659011870981 (-37151727759491448291/10000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2967728469865837229104100305061103654453261236923164451914161377301569553186484321869358242757406963474529324390747528314334948943719331797490627224340616805590166854514946850997413124993277986060849769637866292599505638605738576022161336201720064 (-376516907410626173097/100000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2516517321315585969734470042163165319695686474142387324623359402329194125880931170574970818990883961773390497727280704849046222791062244702418275882552821956206681847910976305170839243008065386068928372474732215461793259678122191268497375486914816 (-235101661378121076561/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2669336803561248455460561786177652725163135719665681418354045465731054047068320214398062202817563360070137972461210869269961355714630847892293225391560031731517182964261177638102377765169961060650133987517269651244158984097034990616851157449863424 (-1873269542024578799949/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2853789710933532660581271847551184866650324456782868183157541395395242976368564943367050848890869488950194201826013011094553308488112257390604410803969084472204867876689617532953430035285529183868171218960685559073747961947534101885450170286330115 (-938279019516653919/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2203637752698889363331340671173272258965527217333200982788714360761357924090984198671891218123793283700357205173493270050947459241435626582409863660809993508583858613574649349470824428225611937529707330728337880244544547050366636595042153521848579 (-938317292979689509497/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3241676132949018653981214938296371149566816390866766615513068385403662443012883340936534035879916462347262962666402673664807366184286119671990517770251106484258381003288353892455988380402064431126881240066392953672729175149708968056234288660869250 (-116676757661939004243/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2925863341249001623277811723769727230717870051630629199660338606592714125731713928572271535070596624359598155384897872335698496825292719144146345362625864956970899592874877425145589181052024337873894042031464249770833619279700129334962285345603714 (-29358352892760509751/7812500000000000000:ℚ) true)))))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3202255039997283743123405591771960612133985702629130764643019584721231078589370809158872211061477200780092881442171361902627994042126703343533745328596308458649659994691316086455707624071301930736372778857195217706268144727139795633826788852257028 (-1874195292404726198049/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3142097464036547494721394848776610644091104787791653983613433000438587951715316633472867140181844660185209188158497819156324271481351000083564202691284035589232960773018135165083126918990201349325085084190043169236406825901205387879225524434796804 (-941322721860469960353/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2867141055394942995241830908365271030599754555566216911719854250647209594876061133455550164161698184594386793522652255775596874155505580237093776064198246496787413421416896118767746815145189624614174204752383736967901226158183938577152957766074629 (-937770720514149500511/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2866390487020341620153425030500195899174173258071145667792389481447267751315450309050552710381584648935115954375072299182891156600552032269634008157505033946651478409639459310264903673873455188287628464992330284544872821025890527351608679799357701 (-934294253308357247037/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2837114100808018209656297303233379814067691784504466100201918342579838207918392686263194186321158396404989299500365923724943546638011711628691803264214451352863249624046845559826506495550948344125062204778354441986164093018153158439467434238705925 (-938982074864489696151/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3125760932863717391350788505776066713297362586457323866723172619749242626953519432350167189775300418208768022931953196438533995488084050780356100330488595067109128211463569239201668454077189651514694400045345187424193223737093296214753635911762181 (-468518141885541891273/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3006483412547568344615971113116241430055544345066737325937926992185475258591639503254886892332109180298953421399732866578075848350105076236223070232005467828962318652720298852994835637516646975012765325049606673956280722607204886816488240148525185 (-936794780682489530817/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2971678408868583131963755861896805508514927818027873621081518842845677214213574228408970140737135988967928350753729258885386705598941649955306615877860700766178123659176707367954083143914563522263204181637390214177470185932037620810571223404544261 (-937469953077896746803/250000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2984228367392273128188241127017453360759533089775638256037611485842127525608917368577668284319646676412257448543023883133164779765207540577290035209423088031814893465472109509804026110079449868231466352424729218431122666313054771920668356600434948 (-1867711349435226923883/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2645293167722058653032139483593455574820442417767801924164182288089614592282459508229610766296286417673902640329107551298845099904093355638884518191452952381565492863298787678407584919668495716774264690076741137064740112586467699904947820907860230 (-58441559245173608199/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2370141407095115426002321559225000214030015967322979870254895132249799510333750527235364486263899939857814086748563420485295422615838981422462631992506474893458893627392704009348992572189862993274494438854080418699193714660195831659646033804640387 (-116905670065489147539/31250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2759069836600395651661093001251538434888555604353827834383150792745647694433884535631587513610422546288478629634387811356443715432617530429602387103971288973853912150996283635728387311875238076719769655142122282030824769558651178983032174594343172 (-187592697261358509243/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2226456349261488504389866826231140395890805947003146162611817200350913708517423237252659120966372691762660933461248420205932493526991431256379062518944209424163173768527681610693567314659710165505496022281342120542455561462023104415900365616681220 (-469997059724033929119/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2415940507945762328462333706025741747890253833651463228865380731569187738816556744173380152064767167102612255928065135300500244107229774949414418725372413991388798890265524511486478459606062037331910171215303666783600255587044712019350688250069252 (-188303950772068767273/50000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3177558277353779027991296937660985946110993100422456729677770076189634386784372726772184024721618537932199170450976277943682433929303760893591987721146539381700562077131715519931746340677752052547315472855633804008857803534665605804422359989256453 (-1878071859540529704219/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2446356369265098878836711741462747668411415846605534420247212401868254816140973126325713158558148785820170165608489028479578339493913005367075980316764621562598469915119740754276546926194272568609169336310340924203835738581107049376986950208884997 (-234733034910631682793/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1982693537263248472796904507844980883606066167824489161954755743274042895066658033714322969392573034878666973855035976586986016831814426064468447579847418693009595035390272241883702577087768973522349051781056548671489506927044465671541246558118149 (-939298521018266847627/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3136988202165079238337990448548359075918889017947680137423848161300106365496726102830164992433004021079069882204804551818367108255104433958213906701266858046565497992146239227468350115149349746299543570720893829500249132559702842078367640046174469 (-939472330220533909179/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2411027483655299288238496627032208064825705437019823645152239968916548451253507690537239042957752059930376420030099287654172805137043363928681207936248551310512623565194549957797765157085244407997067049319730011869879596561247369628867832189034757 (-470594597845637983143/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1841685140238863859710235741759159265380950844376841281691688557904901508915403727846237862465436253472360963448310692925383229745131081753784792607727325682040854909541424797724950227670639016967134804557889600972593099930489614319269627940385029 (-470705766512370502317/125000000000000000000:ℚ) true))))))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2721673189296186995757562567783436008811265313807830314151211160684688129734567680352949762432288652977754287226472994600692654185156562058205981094017188363115892421030470266553026071001244987393935659175150127635831346442510618535414293421260929 (-937385246164643965383/250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3239581673149947161476960079007280753480054545897551478886194676459864477104251085360959936618451523007829651547719619500571675242177506657851787648670297885300749458621402488421555942361220489072610677256637082158822355706497591610924252836733059 (-93281099137211594937/25000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2779008502101275668889674939692487531318146403992396100934307279396236104209717510387984363253395114241795931888391311983599786825097988674354602869732465846828230977212064211457385149292499468914215602067307072839952999234036720268658490962460932 (-938372320616086933023/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250111014925022765061896730507056213763607019205093598681336419766282271941390938005820223501503112055165159520553926614116276382900245604358738367692845397233881318287217845601628593947985741091573213187197152762446790334323938568033283773554819 (-467921404870673212359/125000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3199768287364721710916324110122294802496475096677446388763896542877825413492705406503944234664670741267934612766281164373137016502862519236182394230720422412607075439399699722129524461405336994060698688124258169208840784836504477813256256353820933 (-188151386377563518889/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2718963891681927467608212103770382217624157892489014616386033489176552132470781918847370491260473119055440031267769601437670905135310390473119903153028682891149867235480115436370050539320131823428872356487937170563712598394490261124632758550966533 (-940734876768685490319/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2959169005417049333230855742791903966832791914447658019875998436638152882213347021439171442336780100803190008187617625185276014675984001737726435560031725538000451726099331456611635924232060653154765747687311561320751680657989837119802429415416069 (-117567300917923544391/31250000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3264381763970229605128302766045707031040939644258797587206998227473904243925790868901053864988899638293320209393459366205667655718648562142158419242773057124511264834724135355217429002733319638244291169942863760082166557065105869612108161154318465 (-939951950111641742559/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3101205735292254847245296595800208115902626065587355926859981918437535201321931519073509103618285097505445219485216967715353296220561281723416142537547566969111919492994777675269395692387449033487373577514552817859050242623291425662793966453969025 (-467286694007046133131/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171875149490181073672302847968040534604770869202905952224347875752391440373766368566154624686429271370404947958699734120985031520967387210951133754135035559487900491587595121745185309986625541848746549616112583459193279533824563355787575413026945 (-37403822753200070511/10000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3133624605634593080451493444663074820084898091761263898041516860406096537549595555922721669256968958959913427202289842474307353155245145862358197931270463631264750752994753117905119897681904249213074322927186798546416901902710051479900918607552771 (-46761414343375616247/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2222902349662626185657694271346593825407624938246606292343523036734134144846054173304869326409162025690672056164008052219613711957414163518471606030766708887781731003022564746374590236627703855693738595106792863328231245583209484631590826312560899 (-1882672982680792517853/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2898918259582772941424361016346673632378361932301797340543307676038827512670314494932655018624083635288676090273327395732185425230350662041118219832593099496002888945534771434514183535299874006949554189842034064487778523071530920418361442650910849 (-466762869029666632497/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1299752868307624463482977596798815090738305238583635367644865277915950209696809639204622450664867667053295543761801542570778492686554365006856752342226862321130793010872773234601366293055303836950201331779714422604855266705577848526641781512724609 (-74977783862129492451/20000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3057718664258483425745467319978733622280987264932961395719506876769314748357235915062666586322452798997146824539243433695395647734994446868934068627471578460990165454343569163404011626259855596802699554656815501346621670128214624264859119919325446 (-463797974063307711369/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2559815447909138950338543864221377034307540394585833513329522553714581549476905258439955011487582754027024909688536496409227887996180052673988055037043744011980246842790402057954371378203628635115257608488081311759379389859264395990518991577317636 (-235018547353232757579/62500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1837297899305205686686909146156597718627115587082630869918916077672430545500058394407077988631907640287580633038716798112328470546065328945371960277265491948384411943926719166232659573060775648437891058959233840726938773367779898095251443164029188 (-940089142084510372827/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1898444894001282650957480578861200817660733431276814833506260346936468213307569279007760789631726982350787520779577688290435126056522048634305086586542126219197279043242905730256470666709037136345451581686761177486045404662344946487004661076705542 (-18785281074183463899/5000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2209142485129476357794425456460294275643949760060566562906771405763281955563581650801401108183106574340315313084655413046557620418089699134422456097301233809845310950461162668484986134593955208917110673660769686062687371817054217652063370641301764 (-117478600249125764619/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1747209351699674221916396080714239107260591531496294801262127666587580679099883809965001902948079928567343224181060913177659598918299904860072478758397041797213786357092201654594575007109150474390571357811065425232667461475401006046025603282460932 (-470433737354628697101/125000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1526564363411709371099684528492930177107748524589504725133078412295233677107410152082213139168044772051838254107777198154350527801395753594017304509888887833009004263751383895236272440638809443445802281399443611711144749583682286109796978305057030 (-117686308659070306917/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 823701620850493440537097365442362450136756131186792539585915387978430836677063526517032247068238530903589338834619995481973127474526084975353428305172821341863599141419889814983028782799944395298356696761835487524696089408290553012279076234494212 (-234930777155395180653/62500000000000000000:ℚ) true)))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3252285777413533941766423874912898367063153293570490811205236755784267711415745771681769390792611356532677971580498675693113894261826208559037938333247210593472303439575215314213971565154975067571612097292016730605425228350798134402931369503158401 (-187293805452971226507/50000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2966809299704423872776936958585682572485892000231172096501925006645599946730753352914023177238551675854123711407004150033709807608993798305675205734172687815855388268590466819214891676371750600089650992371245134570479164319873003249506398392230018 (-470732134064216130987/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3239886656669457148414168058282275386204464487402308075896675772758762390501647374376030677232480493426534948036649518631145396733257177837600084933319027176453787019606663902164413648599916061719218704401491527914438013535429225376853239841321090 (-911033961794210547/244140625000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2785345486083266513182226372528696377082137137371742023767546223158371133771489649845820176601187128013736729439597653481584291113974388600613173730091681865214669895975387585614545631952103654528543178337253573391723735036490076823953898026504322 (-234583205817915927069/62500000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2951566114523134977541381256131704791414296158832193251198931486890945371002530209569498080925827772978798170062707807820902484841705628388755920627788225449975580004723237909901150482845446313236850621836105402063311664626079633167339084989911169 (-23336380927925179413/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1359004714323538579887026404690783864570057223588716487796365796639581550292256330697299983106617512827473708390354877212997252811099411907794122211156743884025743715073906908205921140347861302200160967585924961270339721150642885585350584626602114 (-936518456245821214743/250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2929764390161549930636566860819475972036149816558678381211841878329933354579085628755891484250992963215685367048991901033849262043268358743667960534724348447748736694372510695522209049484693413831404889921388400142605661541325083334303591500706053 (-185612702806253448081/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2328632860968849946830208546733486114874069009462304926943427159872263687921881700789622117014227322521972888432579868863587918157704078207358188385175533072001412133220457703907607810784109003398730525422682431707443486119164248999134457320681733 (-46996956003366001833/12500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1836590777212143434117537119378763830680183711303452348918191745172307825821232339441520076856717449795141310234376250413641636444966536697152406589020847782246184258873078676036612630222513112322350758639984759182547229163660922305897590510256389 (-940005633605661878649/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2147206607022740798738713182484498314919568795857180225730171327577249140766876559216553275197726607773858026447953123924625024320006758012610455751759745342353774833345849329213601078668941872777485308740742511152713757285921206086974255014723714 (-466700629923052539429/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1989631397905209099122157420443217300166606060573404281449468441011109522340644909865493730450374640413907715773185468143365413736945323100907993793132773329768164371341283471871493827640817901249977974029405557992175434488236999854521046448910597 (-470048201656119641373/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1525055386536162335402464222237606728136520823675170812973353676206015819455106716618531162436398189114833062468320232024017448908181177443122882032066148443106238977096655526792784346129316991420939907539011659718186282803051782812878424964718853 (-470569837664358622911/125000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1644186340769444707813972258307714423189163961648930872739343873342679593243193000226024914356893310841119621437514486648750264845050838675647292416041643399170193378346520550886240066705619453963493095517354642304287645617595557280183799943459077 (-940470727756102017573/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 982882909803750878284507692510938099554174662362160006220063348016079321099472495589223698635040712228462065270124673274365331164596141496484306464377946937118476878501348968550367159557330833457152350744052220059783273611898108560752592897642626 (-936933036488850908097/250000000000000000000:ℚ) true))))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤452) (j : Fin n) :
    Fin 452 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough452 : ∀ j : Fin 4,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h452 : j.val<452
  · let offset : Fin 4 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough452 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 452 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2899043128571801129210797335373603729194018882357703737619228229584903834971139412948779682706561315745103077590491704957019360972241557002414125423555225500325437971335754278647632673429923722870286211028282741051816853929179698174342904037769472 (-46461239989115513301/12500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2101732441641039661482309915199653844936651280978038846279312754263860180277444066578636239138915306236574205191428806789949017459810705940523781795727878295651793497877460752274730994050226533554422198838293519366340928053642602478952032361963778 (-940102691001827291661/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2900433748191164439479050171107737678174156105380953033912825498154669555920283144548799704359238148400835641578656368922223663527486420091866740189446716302123535151108421580659189315364975062739274975406546980477207785124723791929385655839129860 (-372272753985207590697/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2554643621308498534570263036080675794855269500508233592712803066227512469430056444944853229550103041833985687113703258454075305099813726021738102483698060870008067270966118775607668451860910734423088061296806713756071605113088205592084425457172741 (-1872686413079435923653/500000000000000000000:ℚ) true))))

private theorem packedTree0OK : packedTree0.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 452 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3089373005071002835410716612318854069427336018051499555906875764177962648825435616330240327085022598660322659454173258134679986143669672388892345751571262664916445224650008097849810485711433975995481256606489181871894789728334936455224035712704641 (-1779119241727894875363/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2206158809140077023856652541123080022927228837604154711317283648138547032693601199655084614453089313997192200088003205661834029621966639859862525091809964193931813951728861577848141734137721245516603219581270345744928468674250247208320939589075202 (-470700751773195891291/125000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 452 31 4 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 452 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2690624465685149161755250174245296498045627218697887197866749637538805356479484297551297678684245012887588512817862791875099791122855467279068383503348178885106812433060138603198171775864823346580135151574651299240494005583550630764783088061378816 (-234931451558289239439/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251891531060190185970816268221235402756084908587358678085476616746463607855321309622516976446716507395521391606576972223848010831988485992324086823940734445477600989739613224462238771641144759371603629650768903122440513338288426301186837328728193 (-1872710961887873576469/500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 452 31 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3108636872720660657677680752973103312961155455892863521299549299030094257120778489852099454448746275125202701524099523175891522132711897668657701486792348143106556604470811840146565962980052248071913659670176335780993921321393477118513568733503750 (-1881666509948999289279/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3216608331768027910596026817086964584204166663768119998089121351235238558042012836786095325654913589954323281713138811566667846430693073040313864202981874406851971865911466110025296501600886122956273803343409426717372241535467100668980052306592005 (-926195995754487807/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3170361015322221299140825957181263036539156535767937002346026540698596945433811306395881964902299137694117319022357807953405541205324823891627284555403422232486867523018092795485914777607900337013571572167582269969958597155166869174248502368043269 (-1881978577163774350557/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2947778057198905921280004137594953538333100280797154924214376410169831349941379670460263304246181137849313333065532487540572471171428349268817944411479356588134692108745828684084306630943178991961795072839072488579481075906115743177935084950278405 (-935580827843142413343/250000000000000000000:ℚ) true)))

private theorem packedTree4OK : packedTree4.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 452 31 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3258840617929574617228782318034568001107214588364054679635594849506450350687784301211177245149155313527936378527179220111018454020388444878040204690889878119869352570953556612175176895348524625901698121861373409064243511465269578019557384046706818 (-939563299264300221069/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3225628279916655075518694808082873451110808778257117678056725198700313353527432539631002307951434670221471006794338565263522218186433369615143075736975576266867253271148688501125933026969316598793145154986382373497856165189563031051862659011870981 (-37151727759491448291/10000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 452 31 4 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 452 31 4 :=
  .split 0 false packedTree3 packedTree6

private theorem packedTree7OK : packedTree7.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 452 31 4 :=
  .leaf (decodeClippedLeaf 16 2967728469865837229104100305061103654453261236923164451914161377301569553186484321869358242757406963474529324390747528314334948943719331797490627224340616805590166854514946850997413124993277986060849769637866292599505638605738576022161336201720064 (-376516907410626173097/100000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 452 31 4 :=
  .leaf (decodeClippedLeaf 16 2516517321315585969734470042163165319695686474142387324623359402329194125880931170574970818990883961773390497727280704849046222791062244702418275882552821956206681847910976305170839243008065386068928372474732215461793259678122191268497375486914816 (-235101661378121076561/62500000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 452 31 4 :=
  .leaf (decodeClippedLeaf 16 2669336803561248455460561786177652725163135719665681418354045465731054047068320214398062202817563360070137972461210869269961355714630847892293225391560031731517182964261177638102377765169961060650133987517269651244158984097034990616851157449863424 (-1873269542024578799949/500000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 452 31 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2853789710933532660581271847551184866650324456782868183157541395395242976368564943367050848890869488950194201826013011094553308488112257390604410803969084472204867876689617532953430035285529183868171218960685559073747961947534101885450170286330115 (-938279019516653919/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2203637752698889363331340671173272258965527217333200982788714360761357924090984198671891218123793283700357205173493270050947459241435626582409863660809993508583858613574649349470824428225611937529707330728337880244544547050366636595042153521848579 (-938317292979689509497/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3241676132949018653981214938296371149566816390866766615513068385403662443012883340936534035879916462347262962666402673664807366184286119671990517770251106484258381003288353892455988380402064431126881240066392953672729175149708968056234288660869250 (-116676757661939004243/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2925863341249001623277811723769727230717870051630629199660338606592714125731713928572271535070596624359598155384897872335698496825292719144146345362625864956970899592874877425145589181052024337873894042031464249770833619279700129334962285345603714 (-29358352892760509751/7812500000000000000:ℚ) true)))

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 452 31 4 :=
  .split 1 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 452 31 4 :=
  .split 2 true packedTree9 packedTree12

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 452 31 4 :=
  .split 1 true packedTree8 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 452 31 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3202255039997283743123405591771960612133985702629130764643019584721231078589370809158872211061477200780092881442171361902627994042126703343533745328596308458649659994691316086455707624071301930736372778857195217706268144727139795633826788852257028 (-1874195292404726198049/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3142097464036547494721394848776610644091104787791653983613433000438587951715316633472867140181844660185209188158497819156324271481351000083564202691284035589232960773018135165083126918990201349325085084190043169236406825901205387879225524434796804 (-941322721860469960353/250000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 452 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2867141055394942995241830908365271030599754555566216911719854250647209594876061133455550164161698184594386793522652255775596874155505580237093776064198246496787413421416896118767746815145189624614174204752383736967901226158183938577152957766074629 (-937770720514149500511/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2866390487020341620153425030500195899174173258071145667792389481447267751315450309050552710381584648935115954375072299182891156600552032269634008157505033946651478409639459310264903673873455188287628464992330284544872821025890527351608679799357701 (-934294253308357247037/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2837114100808018209656297303233379814067691784504466100201918342579838207918392686263194186321158396404989299500365923724943546638011711628691803264214451352863249624046845559826506495550948344125062204778354441986164093018153158439467434238705925 (-938982074864489696151/250000000000000000000:ℚ) true)))

private theorem packedTree16OK : packedTree16.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 452 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3125760932863717391350788505776066713297362586457323866723172619749242626953519432350167189775300418208768022931953196438533995488084050780356100330488595067109128211463569239201668454077189651514694400045345187424193223737093296214753635911762181 (-468518141885541891273/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3006483412547568344615971113116241430055544345066737325937926992185475258591639503254886892332109180298953421399732866578075848350105076236223070232005467828962318652720298852994835637516646975012765325049606673956280722607204886816488240148525185 (-936794780682489530817/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2971678408868583131963755861896805508514927818027873621081518842845677214213574228408970140737135988967928350753729258885386705598941649955306615877860700766178123659176707367954083143914563522263204181637390214177470185932037620810571223404544261 (-937469953077896746803/250000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 452 31 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 452 31 4 :=
  .split 0 true packedTree15 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 452 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2984228367392273128188241127017453360759533089775638256037611485842127525608917368577668284319646676412257448543023883133164779765207540577290035209423088031814893465472109509804026110079449868231466352424729218431122666313054771920668356600434948 (-1867711349435226923883/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2645293167722058653032139483593455574820442417767801924164182288089614592282459508229610766296286417673902640329107551298845099904093355638884518191452952381565492863298787678407584919668495716774264690076741137064740112586467699904947820907860230 (-58441559245173608199/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2370141407095115426002321559225000214030015967322979870254895132249799510333750527235364486263899939857814086748563420485295422615838981422462631992506474893458893627392704009348992572189862993274494438854080418699193714660195831659646033804640387 (-116905670065489147539/31250000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 452 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2759069836600395651661093001251538434888555604353827834383150792745647694433884535631587513610422546288478629634387811356443715432617530429602387103971288973853912150996283635728387311875238076719769655142122282030824769558651178983032174594343172 (-187592697261358509243/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2226456349261488504389866826231140395890805947003146162611817200350913708517423237252659120966372691762660933461248420205932493526991431256379062518944209424163173768527681610693567314659710165505496022281342120542455561462023104415900365616681220 (-469997059724033929119/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2415940507945762328462333706025741747890253833651463228865380731569187738816556744173380152064767167102612255928065135300500244107229774949414418725372413991388798890265524511486478459606062037331910171215303666783600255587044712019350688250069252 (-188303950772068767273/50000000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 452 31 4 :=
  .split 2 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 452 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3177558277353779027991296937660985946110993100422456729677770076189634386784372726772184024721618537932199170450976277943682433929303760893591987721146539381700562077131715519931746340677752052547315472855633804008857803534665605804422359989256453 (-1878071859540529704219/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2446356369265098878836711741462747668411415846605534420247212401868254816140973126325713158558148785820170165608489028479578339493913005367075980316764621562598469915119740754276546926194272568609169336310340924203835738581107049376986950208884997 (-234733034910631682793/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1982693537263248472796904507844980883606066167824489161954755743274042895066658033714322969392573034878666973855035976586986016831814426064468447579847418693009595035390272241883702577087768973522349051781056548671489506927044465671541246558118149 (-939298521018266847627/250000000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 452 31 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3136988202165079238337990448548359075918889017947680137423848161300106365496726102830164992433004021079069882204804551818367108255104433958213906701266858046565497992146239227468350115149349746299543570720893829500249132559702842078367640046174469 (-939472330220533909179/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2411027483655299288238496627032208064825705437019823645152239968916548451253507690537239042957752059930376420030099287654172805137043363928681207936248551310512623565194549957797765157085244407997067049319730011869879596561247369628867832189034757 (-470594597845637983143/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1841685140238863859710235741759159265380950844376841281691688557904901508915403727846237862465436253472360963448310692925383229745131081753784792607727325682040854909541424797724950227670639016967134804557889600972593099930489614319269627940385029 (-470705766512370502317/125000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 452 31 4 :=
  .split 2 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 452 31 4 :=
  .split 0 true packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 452 31 4 :=
  .split 1 true packedTree19 packedTree26

private theorem packedTree27OK : packedTree27.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 452 31 4 :=
  .split 0 false packedTree14 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 452 31 4 :=
  .leaf (decodeClippedLeaf 16 2721673189296186995757562567783436008811265313807830314151211160684688129734567680352949762432288652977754287226472994600692654185156562058205981094017188363115892421030470266553026071001244987393935659175150127635831346442510618535414293421260929 (-937385246164643965383/250000000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 452 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3239581673149947161476960079007280753480054545897551478886194676459864477104251085360959936618451523007829651547719619500571675242177506657851787648670297885300749458621402488421555942361220489072610677256637082158822355706497591610924252836733059 (-93281099137211594937/25000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2779008502101275668889674939692487531318146403992396100934307279396236104209717510387984363253395114241795931888391311983599786825097988674354602869732465846828230977212064211457385149292499468914215602067307072839952999234036720268658490962460932 (-938372320616086933023/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250111014925022765061896730507056213763607019205093598681336419766282271941390938005820223501503112055165159520553926614116276382900245604358738367692845397233881318287217845601628593947985741091573213187197152762446790334323938568033283773554819 (-467921404870673212359/125000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 452 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3199768287364721710916324110122294802496475096677446388763896542877825413492705406503944234664670741267934612766281164373137016502862519236182394230720422412607075439399699722129524461405336994060698688124258169208840784836504477813256256353820933 (-188151386377563518889/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2718963891681927467608212103770382217624157892489014616386033489176552132470781918847370491260473119055440031267769601437670905135310390473119903153028682891149867235480115436370050539320131823428872356487937170563712598394490261124632758550966533 (-940734876768685490319/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2959169005417049333230855742791903966832791914447658019875998436638152882213347021439171442336780100803190008187617625185276014675984001737726435560031725538000451726099331456611635924232060653154765747687311561320751680657989837119802429415416069 (-117567300917923544391/31250000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 452 31 4 :=
  .split 0 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 452 31 4 :=
  .split 0 false packedTree29 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 452 31 4 :=
  .leaf (decodeClippedLeaf 16 3264381763970229605128302766045707031040939644258797587206998227473904243925790868901053864988899638293320209393459366205667655718648562142158419242773057124511264834724135355217429002733319638244291169942863760082166557065105869612108161154318465 (-939951950111641742559/250000000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 452 31 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3101205735292254847245296595800208115902626065587355926859981918437535201321931519073509103618285097505445219485216967715353296220561281723416142537547566969111919492994777675269395692387449033487373577514552817859050242623291425662793966453969025 (-467286694007046133131/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171875149490181073672302847968040534604770869202905952224347875752391440373766368566154624686429271370404947958699734120985031520967387210951133754135035559487900491587595121745185309986625541848746549616112583459193279533824563355787575413026945 (-37403822753200070511/10000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3133624605634593080451493444663074820084898091761263898041516860406096537549595555922721669256968958959913427202289842474307353155245145862358197931270463631264750752994753117905119897681904249213074322927186798546416901902710051479900918607552771 (-46761414343375616247/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2222902349662626185657694271346593825407624938246606292343523036734134144846054173304869326409162025690672056164008052219613711957414163518471606030766708887781731003022564746374590236627703855693738595106792863328231245583209484631590826312560899 (-1882672982680792517853/500000000000000000000:ℚ) true)))

private theorem packedTree35OK : packedTree35.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 452 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2898918259582772941424361016346673632378361932301797340543307676038827512670314494932655018624083635288676090273327395732185425230350662041118219832593099496002888945534771434514183535299874006949554189842034064487778523071530920418361442650910849 (-466762869029666632497/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1299752868307624463482977596798815090738305238583635367644865277915950209696809639204622450664867667053295543761801542570778492686554365006856752342226862321130793010872773234601366293055303836950201331779714422604855266705577848526641781512724609 (-74977783862129492451/20000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 452 31 4 :=
  .split 2 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 452 31 4 :=
  .split 1 false packedTree34 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 452 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3057718664258483425745467319978733622280987264932961395719506876769314748357235915062666586322452798997146824539243433695395647734994446868934068627471578460990165454343569163404011626259855596802699554656815501346621670128214624264859119919325446 (-463797974063307711369/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2559815447909138950338543864221377034307540394585833513329522553714581549476905258439955011487582754027024909688536496409227887996180052673988055037043744011980246842790402057954371378203628635115257608488081311759379389859264395990518991577317636 (-235018547353232757579/62500000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 452 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1837297899305205686686909146156597718627115587082630869918916077672430545500058394407077988631907640287580633038716798112328470546065328945371960277265491948384411943926719166232659573060775648437891058959233840726938773367779898095251443164029188 (-940089142084510372827/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1898444894001282650957480578861200817660733431276814833506260346936468213307569279007760789631726982350787520779577688290435126056522048634305086586542126219197279043242905730256470666709037136345451581686761177486045404662344946487004661076705542 (-18785281074183463899/5000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 452 31 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2209142485129476357794425456460294275643949760060566562906771405763281955563581650801401108183106574340315313084655413046557620418089699134422456097301233809845310950461162668484986134593955208917110673660769686062687371817054217652063370641301764 (-117478600249125764619/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1747209351699674221916396080714239107260591531496294801262127666587580679099883809965001902948079928567343224181060913177659598918299904860072478758397041797213786357092201654594575007109150474390571357811065425232667461475401006046025603282460932 (-470433737354628697101/125000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1526564363411709371099684528492930177107748524589504725133078412295233677107410152082213139168044772051838254107777198154350527801395753594017304509888887833009004263751383895236272440638809443445802281399443611711144749583682286109796978305057030 (-117686308659070306917/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 823701620850493440537097365442362450136756131186792539585915387978430836677063526517032247068238530903589338834619995481973127474526084975353428305172821341863599141419889814983028782799944395298356696761835487524696089408290553012279076234494212 (-234930777155395180653/62500000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 452 31 4 :=
  .split 2 false packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 452 31 4 :=
  .split 1 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 452 31 4 :=
  .split 0 false packedTree38 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 452 31 4 :=
  .leaf (decodeClippedLeaf 16 3252285777413533941766423874912898367063153293570490811205236755784267711415745771681769390792611356532677971580498675693113894261826208559037938333247210593472303439575215314213971565154975067571612097292016730605425228350798134402931369503158401 (-187293805452971226507/50000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 452 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2966809299704423872776936958585682572485892000231172096501925006645599946730753352914023177238551675854123711407004150033709807608993798305675205734172687815855388268590466819214891676371750600089650992371245134570479164319873003249506398392230018 (-470732134064216130987/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3239886656669457148414168058282275386204464487402308075896675772758762390501647374376030677232480493426534948036649518631145396733257177837600084933319027176453787019606663902164413648599916061719218704401491527914438013535429225376853239841321090 (-911033961794210547/244140625000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2785345486083266513182226372528696377082137137371742023767546223158371133771489649845820176601187128013736729439597653481584291113974388600613173730091681865214669895975387585614545631952103654528543178337253573391723735036490076823953898026504322 (-234583205817915927069/62500000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 452 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2951566114523134977541381256131704791414296158832193251198931486890945371002530209569498080925827772978798170062707807820902484841705628388755920627788225449975580004723237909901150482845446313236850621836105402063311664626079633167339084989911169 (-23336380927925179413/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1359004714323538579887026404690783864570057223588716487796365796639581550292256330697299983106617512827473708390354877212997252811099411907794122211156743884025743715073906908205921140347861302200160967585924961270339721150642885585350584626602114 (-936518456245821214743/250000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 452 31 4 :=
  .split 2 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 452 31 4 :=
  .split 1 false packedTree45 packedTree48

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 452 31 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2929764390161549930636566860819475972036149816558678381211841878329933354579085628755891484250992963215685367048991901033849262043268358743667960534724348447748736694372510695522209049484693413831404889921388400142605661541325083334303591500706053 (-185612702806253448081/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2328632860968849946830208546733486114874069009462304926943427159872263687921881700789622117014227322521972888432579868863587918157704078207358188385175533072001412133220457703907607810784109003398730525422682431707443486119164248999134457320681733 (-46996956003366001833/12500000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 452 31 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1836590777212143434117537119378763830680183711303452348918191745172307825821232339441520076856717449795141310234376250413641636444966536697152406589020847782246184258873078676036612630222513112322350758639984759182547229163660922305897590510256389 (-940005633605661878649/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2147206607022740798738713182484498314919568795857180225730171327577249140766876559216553275197726607773858026447953123924625024320006758012610455751759745342353774833345849329213601078668941872777485308740742511152713757285921206086974255014723714 (-466700629923052539429/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1989631397905209099122157420443217300166606060573404281449468441011109522340644909865493730450374640413907715773185468143365413736945323100907993793132773329768164371341283471871493827640817901249977974029405557992175434488236999854521046448910597 (-470048201656119641373/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1525055386536162335402464222237606728136520823675170812973353676206015819455106716618531162436398189114833062468320232024017448908181177443122882032066148443106238977096655526792784346129316991420939907539011659718186282803051782812878424964718853 (-470569837664358622911/125000000000000000000:ℚ) true)))

private theorem packedTree51OK : packedTree51.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 452 31 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1644186340769444707813972258307714423189163961648930872739343873342679593243193000226024914356893310841119621437514486648750264845050838675647292416041643399170193378346520550886240066705619453963493095517354642304287645617595557280183799943459077 (-940470727756102017573/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 982882909803750878284507692510938099554174662362160006220063348016079321099472495589223698635040712228462065270124673274365331164596141496484306464377946937118476878501348968550367159557330833457152350744052220059783273611898108560752592897642626 (-936933036488850908097/250000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 452 31 4 :=
  .split 2 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 452 31 4 :=
  .split 1 false packedTree50 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 452 31 4 :=
  .split 0 false packedTree49 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 452 31 4 :=
  .split 0 true packedTree44 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 452 31 4 :=
  .split 1 true packedTree33 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 452 31 4 :=
  .split 2 true packedTree28 packedTree57

private theorem packedTree58OK : packedTree58.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 452 31 4 :=
  .split 2 false packedTree7 packedTree58

private theorem packedTree59OK : packedTree59.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 452 31 4 :=
  .split 1 false packedTree2 packedTree59

private theorem packedTree60OK : packedTree60.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree59OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree60 from rfl]
  exact packedTree60OK

private theorem numeric310Collision114S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision114S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision114S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_114 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 114).1 (representativePattern 114).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 114 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,true,true],![false,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision114S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,true],![false,true,true]]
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
      (representativePattern 114).1 (representativePattern 114).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_114

#print axioms solution
