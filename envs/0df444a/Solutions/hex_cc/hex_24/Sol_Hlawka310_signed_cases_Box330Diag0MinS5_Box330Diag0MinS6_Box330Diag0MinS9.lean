-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Diag0MinS5_Box330Diag0MinS6_Box330Diag0MinS9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T19:11:39.661412+00:00
-- url     : https://prove2.me/submissions/c5ba72a5-78cc-4b15-8ed4-94e6548fcf5b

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

private def gridExponents310SharedP251D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114883984392, 10114883984395), (10230185370998, 10230185371001), (10345902448039, 10345902448042),
  (10462033523797, 10462033523800), (10578576926225, 10578576926228), (10695531002572, 10695531002575), (10812894119018, 10812894119021),
  (10930664660319, 10930664660322), (11048841029462, 11048841029465), (11167421647322, 11167421647325), (11286404952338, 11286404952341),
  (11405789400193, 11405789400196), (11525573463497, 11525573463500), (11645755631488, 11645755631491), (11766334409730, 11766334409733),
  (11887308319827, 11887308319830), (12008675899138, 12008675899141), (12130435700504, 12130435700507), (12252586291977, 12252586291980),
  (12375126256557, 12375126256560), (12498054191940, 12498054191943), (12621368710262, 12621368710265), (12745068437859, 12745068437862),
  (12869152015026, 12869152015029), (12993618095787, 12993618095790), (13118465347665, 13118465347668), (13243692451460, 13243692451463),
  (13369298101033, 13369298101036), (13495281003092, 13495281003095), (13621639876986, 13621639876989), (13748373454501, 13748373454504),
  (13875480479663, 13875480479666), (14002959708542, 14002959708545), (14130809909064, 14130809909067), (14259029860824, 14259029860827),
  (14387618354906, 14387618354909), (14516574193705, 14516574193708), (14645896190752, 14645896190755), (14775583170545, 14775583170548),
  (14905633968381, 14905633968384), (15036047430196, 15036047430199), (15166822412403, 15166822412406), (15297957781735, 15297957781738),
  (15429452415095, 15429452415098), (15561305199402, 15561305199405), (15693515031449, 15693515031452), (15826080817755, 15826080817758),
  (15959001474425, 15959001474428), (16092275927015, 16092275927018), (16225903110392, 16225903110395), (16359881968605, 16359881968608),
  (16494211454751, 16494211454754), (16628890530854, 16628890530857), (16763918167731, 16763918167734), (16899293344879, 16899293344882),
  (17035015050348, 17035015050351), (17171082280625, 17171082280628), (17307494040521, 17307494040524), (17444249343051, 17444249343054),
  (17581347209332, 17581347209335), (17718786668465, 17718786668468), (17856566757433, 17856566757436), (17994686520996, 17994686520999),
  (18133145011583, 18133145011586), (18271941289197, 18271941289200), (18411074421310, 18411074421313), (18550543482770, 18550543482773),
  (18690347555702, 18690347555705), (18830485729415, 18830485729418), (18970957100309, 18970957100312), (19111760771784, 19111760771787),
  (19252895854154, 19252895854157), (19394361464554, 19394361464557), (19536156726859, 19536156726862), (19678280771595, 19678280771598),
  (19820732735859, 19820732735862), (19963511763237, 19963511763240), (20106617003723, 20106617003726), (20250047613640, 20250047613643),
  (20393802755563, 20393802755566), (20537881598243, 20537881598246), (20682283316530, 20682283316533), (20827007091304, 20827007091307),
  (20972052109397, 20972052109400), (21117417563526, 21117417563529), (21263102652221, 21263102652224), (21409106579757, 21409106579760),
  (21555428556084, 21555428556087), (21702067796766, 21702067796769), (21849023522907, 21849023522910), (21996294961095, 21996294961098),
  (22143881343333, 22143881343336), (22291781906979, 22291781906982), (22439995894684, 22439995894687), (22588522554330, 22588522554333),
  (22737361138974, 22737361138977), (22886510906787, 22886510906790), (23035971120996, 23035971120999), (23185741049830, 23185741049833),
  (23335819966460, 23335819966463), (23486207148948, 23486207148951), (23636901880191, 23636901880194), (23787903447866, 23787903447869),
  (23939211144384, 23939211144387), (24090824266829, 24090824266832), (24242742116914, 24242742116917), (24394964000930, 24394964000933),
  (24547489229692, 24547489229695), (24700317118498, 24700317118501), (24853446987074, 24853446987077), (25006878159531, 25006878159534),
  (25160609964316, 25160609964319), (25314641734168, 25314641734171), (25468972806074, 25468972806077), (25623602521220, 25623602521223),
  (25778530224952, 25778530224955), (25933755266730, 25933755266733), (26089277000086, 26089277000089), (26245094782583, 26245094782586),
  (26401207975772, 26401207975775), (26557615945153, 26557615945156), (26714318060134, 26714318060137), (26871313693990, 26871313693993),
  (27028602223826, 27028602223829), (27186183030540, 27186183030543), (27344055498778, 27344055498781), (27502219016907, 27502219016910),
  (27660672976967, 27660672976970)
]

private def supportGrid310SharedP251D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP251D80N128[i.val]!⟩

private theorem supportGridValid310SharedP251D80N128 : supportGrid310SharedP251D80N128.Valid (251/171:ℚ) (251/171:ℚ) := by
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

private def model_packet0 : ClippedChartReplay 128 32 8 1 where
  core := ⟨⟨(589305113/517700000:ℚ),(6161053713/2588500000:ℚ),(877/1250:ℚ),(2477779994169/10000000000000:ℚ),(862511342611/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP251D80N128 (by decide) (251/171:ℚ) 1468991667070673083353657696224788125225738797518135643348300638841630113002319109170408500922164822489821449880974533948509326765741794288016994081102933378466943730112960360879754326694977198491176066512357034796718753414451729477724714576305070152116578863121364730198612925223970143311798408791619719211443383703378859058733483968657565250906230877538684476882495766049645461644164286642505110366929576469264449924646105214664552810393508989464062062014066663962526168133502087189666934003281540307787930637543005499467545314999341780468314744291751638832269881138761545759826115127122970684731326516376330990306126006770097776601718805398297592226771886573661069074917954556654085652393311851364550030281433580185898767363482818113144308375956872862421212939427695384923845921808902854153392643286900134794456519181615690892 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(379623/100000000:ℚ),(379623/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000011841/10000000000000:ℚ),(1656633/100000000:ℚ),(379623/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968074737053/10000000000000:ℚ),(379239/100000000:ℚ),(733411/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968074736841/10000000000000:ℚ),(165497/10000000:ℚ),(733411/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011841/10000000000000:ℚ),(379623/100000000:ℚ),(1656633/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968074737053/10000000000000:ℚ),(733411/25000000:ℚ),(379239/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011841/10000000000000:ℚ),(1656633/100000000:ℚ),(1656633/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9968074736841/10000000000000:ℚ),(733411/25000000:ℚ),(165497/10000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 32 8 1 :=
  .split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3324957601555039843070496783147081585051895282026661592483309220710570465981194158271330494180662757153855238656599041023933751703806826475556122286516652587821306021505729231453266860191611996052201979788897762663734905187749342684633937437651200 (-619553772318833923047231/161781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3315318543894478819177118240969656367962820110076051713237735808652604753347583835482522791917244816649808618203652989496819436954534867107025336799095607418858031075863037440743951297215883196317489962849098476980017577054364941614323228076798208 (-30887883797304418960227/8089062500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3300755496185343946049722846100846459145495047788653670460919182043978983544655350119288360473944927166753071658351314437851529923535694091066917422821016776552208658380986199937487595517172896503460186403388084353244716582687083412110465562439936 (-4920352678982242743205059/1294250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3323928982187974235789187825633156478380448387359371867812619801935624934276770740367660938048786335716295517502064311141651575380862976817456724497881525735714099488135833868589959364412126508165748489336139589229312944734769550422727011908370560 (-4954896869014677386018739/1294250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3319828361687204275347853418943142866044250305586046664474218726221337871137802486297648542365497080575203000674681906082381028513006029488372427209630500389098633342509671253663542658129061686393069029189140651450883891469333889801876679872606465 (-9897568314751599852956217/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3323096209697943127633059196382134056192561492637581851890315130416910303112951978998642545397016631510760103808428108616862260073997642348876559927401133221993402477838319075665376070493640635159515712911100915276975758298817442037372733015470210 (-9907310903077276239356217/2588500000000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (501/160:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP251D80N128 (251/171:ℚ) := by
  decide +kernel

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed330BoxG0S5 (p : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(501/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (501/160:ℚ) (251/80:ℚ) (251/171:ℚ) supportGrid310SharedP251D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP251D80N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG0S5 (p K : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((6161053713/2588500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((589305113/517700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12477779994169/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2477779994169/10000000000000:ℚ):ℚ):ℝ)=(12477779994169/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(14202802679391/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2477779994169/10000000000000:ℚ):ℚ):ℝ)+(((862511342611/5000000000000:ℚ):ℚ):ℝ)=(14202802679391/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (501/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12477779994169/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(501/160:ℚ)) ⟨12477779994169, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14202802679391/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(501/160:ℚ)) ⟨14202802679391, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG0S5 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def model_packet1 : ClippedChartReplay 64 31 8 1 where
  core := ⟨⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP503D160N64 (by decide) (503/343:ℚ) 19010563501359442124903227623349481627880203605597250932208262649949044438158684564421664904906512261321212082052727487566967935233537423813479760081306756589317902626375134018985789761080724258782960009766703535331214056581926552035238202976592153860624230874469169019055941607929162470996733832139665724256887364051211194195343723283485819870549455128915113685412062013822707181559802295793316183046656828022999114944136283005715147023246642972818858020954716142368733918618546379582839470004371848664232553457954492157719720727149427051113915776437832741783074735360743066695892414010947785620515590816449438701146847181134498045791652065580982596588711582780758848146425312070285970662651652491701165765623886286453826279337605863555527793184291040389396699724900319609940159240018898608126725084059 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373977/100000000:ℚ),(373977/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819563/50000000:ℚ),(373977/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4984185638189/5000000000000:ℚ),(373603/100000000:ℚ),(116171/4000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968371280541/10000000000000:ℚ),(1637499/100000000:ℚ),(116171/4000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373977/100000000:ℚ),(819563/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4984185638189/5000000000000:ℚ),(116171/4000000:ℚ),(373603/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819563/50000000:ℚ),(819563/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9968371280541/10000000000000:ℚ),(116171/4000000:ℚ),(1637499/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 31 8 1 :=
  .split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3335809612716032469060199860613928791870867968337688942088775693347102761852875308078891976476160861595537585716529420825599668309470627828453544453447653433726342917059043890086131172879197591538577014175370757039345476902309946897099970630852864 (-1494759677893893169345143/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3325500289370309962204632627902412393307246596815997517784955266277943633199679740716206656193665198223516897496027452364992851191016851899456857400950812181355089388748228033922970264463370805964762321020103668357324238840036540222414303291973888 (-2980280221180998235351119/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3310210063430951928461398896652164425018592766124457853939461640826752721182813470038267315030702183914189115587496558729843778218993618109602199783179116097815786938277736266411348525527004667729463323099898515996609747137640682756700282715840768 (-1483288654460434169853381/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333993282050219607324989754680610407317148362784362245459691175430583264645172387030050249409912720569585453754152450770641192279429342762332183935359377706828718381447518871421664125180519195364001684745001831920630213584699362478964938340130944 (-74697290773208121688539/19452500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3332927311383557329359972137141255341367917086730952168551289978223534128028113853622537476639380187847510240065313664638038724272135132298468278877896414767230915432635793886788551438486955604994208006286373216961868376112682947611942539149385985 (-74673405821859794440287/19452500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333367400336127189218120154042662832159650953623257861210179776639141670682979370992836483033617855490405845692913747525121121267238127975861711146587614970529692235005367007016655189534908361160945102109398026786582291934365831591341175853752450 (-1493665340131785963978381/389050000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (251/80:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed330BoxG0S6 (p : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(251/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (251/80:ℚ) (503/160:ℚ) (503/343:ℚ) supportGrid310SharedP503D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP503D160N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG0S6 (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9237751389/3890500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((887355589/778100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12472278944403/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)=(12472278944403/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(887054976683/625000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)+(((68824027301/400000000000:ℚ):ℚ):ℝ)=(887054976683/625000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (251/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12472278944403/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(251/80:ℚ)) ⟨12472278944403, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(887054976683/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(251/80:ℚ)) ⟨887054976683, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG0S6 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP127D40N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114249074312, 10114249074315), (10228906074487, 10228906074490), (10343969302308, 10343969302311),
  (10459437079559, 10459437079562), (10575307747641, 10575307747644), (10691579667199, 10691579667202), (10808251217751, 10808251217754),
  (10925320797337, 10925320797340), (11042786822172, 11042786822175), (11160647726304, 11160647726307), (11278901961290, 11278901961293),
  (11397547995876, 11397547995879), (11516584315678, 11516584315681), (11636009422886, 11636009422889), (11755821835962, 11755821835965),
  (11876020089349, 11876020089352), (11996602733195, 11996602733198), (12117568333071, 12117568333074), (12238915469706, 12238915469709),
  (12360642738722, 12360642738725), (12482748750380, 12482748750383), (12605232129332, 12605232129335), (12728091514369, 12728091514372),
  (12851325558194, 12851325558197), (12974932927179, 12974932927182), (13098912301143, 13098912301146), (13223262373130, 13223262373133),
  (13347981849190, 13347981849193), (13473069448167, 13473069448170), (13598523901494, 13598523901497), (13724343952987, 13724343952990),
  (13850528358648, 13850528358651), (13977075886475, 13977075886478), (14103985316265, 14103985316268), (14231255439436, 14231255439439),
  (14358885058842, 14358885058845), (14486872988595, 14486872988598), (14615218053893, 14615218053896), (14743919090850, 14743919090853),
  (14872974946330, 14872974946333), (15002384477784, 15002384477787), (15132146553087, 15132146553090), (15262260050390, 15262260050393),
  (15392723857959, 15392723857962), (15523536874031, 15523536874034), (15654698006664, 15654698006667), (15786206173595, 15786206173598),
  (15918060302100, 15918060302103), (16050259328853, 16050259328856), (16182802199795, 16182802199798), (16315687870000, 16315687870003),
  (16448915303543, 16448915303546), (16582483473377, 16582483473380), (16716391361203, 16716391361206), (16850637957354, 16850637957357),
  (16985222260669, 16985222260672), (17120143278381, 17120143278384), (17255400025995, 17255400025998), (17390991527183, 17390991527186),
  (17526916813664, 17526916813667), (17663174925104, 17663174925107), (17799764909001, 17799764909004), (17936685820587, 17936685820590),
  (18073936722719, 18073936722722), (18211516685785, 18211516685788), (18349424787595, 18349424787598), (18487660113295, 18487660113298),
  (18626221755262, 18626221755265), (18765108813016, 18765108813019), (18904320393124, 18904320393127), (19043855609112, 19043855609115),
  (19183713581374, 19183713581377), (19323893437089, 19323893437092), (19464394310129, 19464394310132), (19605215340979, 19605215340982),
  (19746355676652, 19746355676655), (19887814470609, 19887814470612), (20029590882679, 20029590882682), (20171684078980, 20171684078983),
  (20314093231841, 20314093231844), (20456817519727, 20456817519730), (20599856127164, 20599856127167), (20743208244666, 20743208244669),
  (20886873068661, 20886873068664), (21030849801424, 21030849801427), (21175137651004, 21175137651007), (21319735831154, 21319735831157),
  (21464643561267, 21464643561270), (21609860066311, 21609860066314), (21755384576756, 21755384576759), (21901216328519, 21901216328522),
  (22047354562893, 22047354562896), (22193798526492, 22193798526495), (22340547471183, 22340547471186), (22487600654030, 22487600654033),
  (22634957337235, 22634957337238), (22782616788076, 22782616788079), (22930578278854, 22930578278857), (23078841086834, 23078841086837),
  (23227404494189, 23227404494192), (23376267787948, 23376267787951), (23525430259938, 23525430259941), (23674891206734, 23674891206737),
  (23824649929607, 23824649929610), (23974705734470, 23974705734473), (24125057931830, 24125057931833), (24275705836735, 24275705836738),
  (24426648768730, 24426648768733), (24577886051802, 24577886051805), (24729417014337, 24729417014340), (24881240989072, 24881240989075),
  (25033357313047, 25033357313050), (25185765327562, 25185765327565), (25338464378132, 25338464378135), (25491453814437, 25491453814440),
  (25644732990288, 25644732990291), (25798301263577, 25798301263580), (25952157996234, 25952157996237), (26106302554193, 26106302554196),
  (26260734307341, 26260734307344), (26415452629484, 26415452629487), (26570456898305, 26570456898308), (26725746495324, 26725746495327),
  (26881320805860, 26881320805863), (27037179218994, 27037179218997), (27193321127526, 27193321127529), (27349745927945, 27349745927948),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP127D40N128[i.val]!⟩

private theorem supportGridValid310SharedP127D40N128 : supportGrid310SharedP127D40N128.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords : Array ℕ := #[944536694739105812535555261551029078642070209970733757342502100170172247656497467911371260009247912439596984586318262941686124510104040538724516976686999350068882874411324055982020840825569641623050932927817172191999881162456629253003072440277618034956195989604427606324087359207587689485380548401190537152597337605659433187828084291800109304756497704094601313226406294211400900842432946263205231436502636310780296,
  896931530037660609409075775869622964426155906793947187456628298077384121491868800226699544643631241422222579327720922626825244505552284629787607918356622359405721928128899586355716798215957480904068159002930935370652194161643516160175723285883447960689956648487561920803027145112680332400541983285240908766559134969722436459645118201964042510171294293287435597796796617645282180313913799766226129146042576846795142,
  358648028486056715965721591619060682520436286830732802005125978176283570592657864273603798239402103411803514286476676360121735422685556450698909240903535302909812252875035857026579009566848670426303272299253085912915134239928019301981004139945927021488432535416312985192419373225010833604467807186505738029895200987824604225625184892604258740982035442593620369971416412029527755768689243007543730370692936421432757,
  862955253848565179261955762411339446740931041924999323040232457468104202445139444071134798377991244329132461349654196251506498760049196490255095958977281232152392878995899967370292380770953428148318022584307069943327849821461414766645762055281168261694320318063315558914216238800295993381314268799504727954212800528447729948793566070756818946035074548489961872391476318332102960851822030886950746063661705934657616,
  883983337190147714267335880839070228187633183756443053220923445475018193677660083365939629979819933372482787290062202195389819302980041883975482606693195267908727465819436518941901586966977907284166660842508656837162175518202965991534877430243291414278182995977245674104529939256041744061923925199081946382324701806542977651872717280065148982433697515209856339579479605058615495325309543348254079130307687718510912,
  875604165678053154883095442658702253003392336817314723262790265723924431757888649684732075955133304680768260449254101787583587463622844009003247733744112033344544074473729207414650240397952911735256822305461210141682925618760207985735367420992724377325372255439579641004773226706687475199376438515223285085699374728580977200537247354122309383192129381791689114419186525262063069938169391245159051531816595967760959,
  364576055310290454665928161045257419501593864738871945523773750819101999389768466281273618571071136527933893206426743203802392411129142995216952255104507288766049587190043284925813117743063986375079249647679879101479672605474478408332973731108496208326165353560755720559953311387031502699107126461572516161158960544975696043039293058582408471374165382153766294048901925425181287710857709645201381231909291218697906,
  366900165508413828752382947388636244095541539933571570313787382426843007218530753522524317188778838133569525296264035149868304832804939783879709626935782083903869837326576403514094157904602340886699445467871110330965834568007100717446904252924056462870436075791202019156247650056627942700592258126158950592263905116063127370602189671723931372608728901416464799041376802168039244830863345306459458288826043687542282,
  946522634051497206224386909048628590504961962212273747222278183756396981771374592847600683038926244592383474408316986310062995512602310018575290787947017153908530550120127411312853820579494431064385467991890069910686998034572355230341666001122267609413149057011013826605781143558365391755019154639952021581856692834370813910615800899607024887957340825911808992271832769961253118666488369454811902811118970150325201,
  887095931334964217428148478411957562631483474493898658532805300052735537515867719937410622010779368173716218059879738829350422158878335044757050716226967237570830190138197880248933744368032513407846410908138888791198879286411786964020465816648490122653520646053243737321391248960283404854138628972191730223260961054224763965897752121687313523143967914838606685417488558127961093285938087708084071104010058239570765,
  942124808673025582318681163349613033092623718714766782844384773024012197497925351360180262172540521877961908058568467971427800631748977836899917980779622858280714941874841684790919598227859467534220900059753743598187169306753964936869081903705141907260253108723359792546784874180101400446212318872776445291680650014189509186711379979391074211408822540515557169348131562438643676256973931751048767018878476572408141,
  896286281776424995969747159384655117797616957708406099910711133019857925174256002003297243051553756895070689614772313450112923570600439972675266045166182782720376091530417168910931928856916942048160255329639462826526060604729099749596047422244898797303290982282442597284835472459103540372228542036157807270325799135521002630857257266320528228214345540485659393178935370240087201267850978836143834479729839408580960,
  897860589221698274534565243513162850372901979104497475683711213796851368649180306001728851016032021729992251604825179405843867175687415029507075392536185500045597650736090529191000370088584206948993736723112771872057032723647084030713783428784881528514645983283397053408021965460471807579571394105423676183555146049809302083391790394436494902694113391166576020339405744598954515189167526801778263686432433931580757,
  8598453135937805271933924384043919388650068436133386268173545966771977894715543785319652878079280540875]

private def model_packet2 : ClippedChartReplay 128 212 41 1 where
  core := ⟨⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N128 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000001669/10000000000000:ℚ),(78711/100000000:ℚ),(78711/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000001669/10000000000000:ℚ),(8791/50000000:ℚ),(78711/100000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9999617946079/10000000000000:ℚ),(437/312500:ℚ),(8791/50000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(1999847180713/2000000000000:ℚ),(69919/50000000:ℚ),(69919/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996580970419/10000000000000:ℚ),(78703/100000000:ℚ),(156439/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000373/625000000000:ℚ),(78711/100000000:ℚ),(352233/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996580970419/10000000000000:ℚ),(156439/25000000:ℚ),(78703/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996580970851/10000000000000:ℚ),(88049/25000000:ℚ),(156439/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(625000000373/625000000000:ℚ),(352233/100000000:ℚ),(78711/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000373/625000000000:ℚ),(352233/100000000:ℚ),(352233/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9996580970419/10000000000000:ℚ),(156439/25000000:ℚ),(17581/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(1249693444763/1250000000000:ℚ),(20499/5000000:ℚ),(5593/4000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(10000000002329/10000000000000:ℚ),(8791/50000000:ℚ),(8791/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9997698298729/10000000000000:ℚ),(20499/5000000:ℚ),(22897/25000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(5/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(19995582589597/20000000000000:ℚ),(64549/20000000:ℚ),(94031/50000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(999938665669/1000000000000:ℚ),(69919/50000000:ℚ),(91597/100000000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(9996428537429/10000000000000:ℚ),(49719/10000000:ℚ),(94021/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(9997246151011/10000000000000:ℚ),(25623/6250000:ℚ),(94031/50000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(4999467201889/5000000000000:ℚ),(69917/50000000:ℚ),(2351/1250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(1999923589463/2000000000000:ℚ),(7871/10000000:ℚ),(437/312500:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9993502031403/10000000000000:ℚ),(210379/25000000:ℚ),(69893/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9994511145851/10000000000000:ℚ),(625689/100000000:ℚ),(204971/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9995859563511/10000000000000:ℚ),(204971/50000000:ℚ),(204971/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(5/64:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(9996949776011/10000000000000:ℚ),(12909/4000000:ℚ),(12909/4000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(19999235891583/20000000000000:ℚ),(437/312500:ℚ),(3927/100000000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(3998234891497/4000000000000:ℚ),(497159/100000000:ℚ),(32269/10000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(9996404669761/10000000000000:ℚ),(204971/50000000:ℚ),(12909/4000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/64:ℚ),(1/32:ℚ)⟩,⟨(2499893818551/2500000000000:ℚ),(437/312500:ℚ),(31237/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(3998016874047/4000000000000:ℚ),(409897/100000000:ℚ),(497159/100000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9991815010203/10000000000000:ℚ),(841437/100000000:ℚ),(102457/25000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999923589463/2000000000000:ℚ),(437/312500:ℚ),(7871/10000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(1248808369941/1250000000000:ℚ),(156379/25000000:ℚ),(841437/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993162727101/10000000000000:ℚ),(625689/100000000:ℚ),(625689/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996580970851/10000000000000:ℚ),(156439/25000000:ℚ),(88049/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4984765629483/5000000000000:ℚ),(2789733/100000000:ℚ),(351899/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004483/5000000000000:ℚ),(1570983/100000000:ℚ),(352233/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4984765629483/5000000000000:ℚ),(351899/100000000:ℚ),(2789733/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4984765629483/5000000000000:ℚ),(784749/50000000:ℚ),(2789733/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004483/5000000000000:ℚ),(352233/100000000:ℚ),(1570983/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004483/5000000000000:ℚ),(1570983/100000000:ℚ),(1570983/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4984765629483/5000000000000:ℚ),(2789733/100000000:ℚ),(784749/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(43441339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩],![⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(313200037/5000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(313200037/5000000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(313200037/5000000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(313200037/5000000000000:ℚ)⟩],![⟨(3151000493/10000000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(313200037/5000000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(313200037/5000000000000:ℚ),(313200037/5000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(280433031/500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(280433031/500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(280433031/500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(3151000493/10000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(3151000493/10000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(3151000493/10000000000000:ℚ)⟩],![⟨(43441339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(3881377/2000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(3881377/2000000000000:ℚ)⟩],![⟨(3151000493/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(3151000493/10000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(3151000493/10000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(3151000493/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(3151000493/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(3151000493/10000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(3151000493/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(3151000493/10000000000000:ℚ)⟩],![⟨(43441339/2500000000000:ℚ),(3881377/2000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(3881377/2000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩],![⟨(3151000493/10000000000000:ℚ),(3151000493/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(3151000493/10000000000000:ℚ)⟩,⟨(3151000493/10000000000000:ℚ),(3151000493/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩],![⟨(280433031/500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(280433031/500000000000:ℚ)⟩],![⟨(43441339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 212 41 1 :=
  .split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3378993210952313738863227537492752767672501647076277194767739923398371062221567161721739221949785444204294859459738372260107252419724969425734941631264021283798812793453438631072525382499643606559721768764206987835359790618518794594585112970489985 (-1387431507922514059984917/356500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3379386832179304471620770438589728638722213671270101731089552780041734035965255616609811649848884222388475148699305111556945378429506820397200609621600866556260272655965301292304726014633295288195558909411994772060493954677003834396235740761989249 (-693796566494791908034917/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379459372883193325077682950197317449722361376264374085262258666401800548390153196908680254422798212293443328831182221945840040509007663812326526149238245309219267291002510096809120049587203141579636222476360590680332058302603358349618676830453889 (-1387622928077392458784917/356500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3378889622306222036302594509101750161706547734502006729612672590171112681192432129842586800362060356105527627181146168953310313668706846203526249077700118879197520812982104477335243365802105404660840117458866495294986691625752328187996016796385409 (-1387388964949686011884917/356500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3379381753027685558131423475429641327996392909893464273247974020182384525584374493348243705385652876183935162333066574470085299663855768492366861238214189299263379287382794763644845259914512883212063463676584599984580967384458114034355222988599425 (-173448883026323779304823/44562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379457705879585617961850842185456730972395384061471898248177480685516398390770420890235957916605370045732241026558440622898360100019700078665909129160202694506465787639856573641797862940579106148076697632189493813926139384437516652937513372844161 (-277524450784332625333209/71300000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3379422021583596668297638455221765111756390479345054085894644675141557483296475848010062417807321617331087311117199175896958869391282457609465319032890172927159839050350308942532340077712684294156112967174560523131935057831554043073867758315085953 (-173450944746347168201427/44562500000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379266521403267890890086227291018555913759058925096509025046705344297346301478716945501015963034381436766902988171601389516663676161804665400938385798773586945480880278718858955110226586628739101434761579061319841526014733204978953562082957885571 (-693771869447121067909917/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379266521403267890890086234351001776404174693990721327688501085542727996037609985140964271328437029539969526301473705508964205257416450251351557303448506586888216194994571635213895047085877188863783668887573463815916891437962093958022195877265537 (-1387543715376512472803667/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3378830626006649504870089637168729635855987987143486360480225979705638255211739081965553607464666318108941660552731953569590751773584175671928533151874698691646171420565370314013718622572318825861750541571417446172048126421146911730185736789377153 (-86710296986535133120839/22281250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3371214841881702880182282091209754993217286702584785886929945621536932259110246781590783289454998875555400818095631711809593058198914390957106850221675881547740675707234522279687091244014390258062619648279740916396260694029494229374151970185359621 (-1384237678938002273652291/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379461065933733180465645952974556050229435255439048935086059175325987337212109529191559649162706197101850840945554461336856386616528782421826606337238036885261792853373816297562070394178850122999706815602679849757148476898377871504955113697349761 (-86726475391784650702089/22281250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379130035482845008199895666473006576185216554235717160859173478229224731136980884574922046965972321531815713482756994829380493473107211543564503933469399209424301205174970453628198060167365507125272685666714892185101122926531859308976828831490179 (-1387487693494030782873501/356500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379044236890883797618110698057959650551988311768362629924239478800613679785680725660586381628686850550054570046504746798152636239705649555817190173470516836493844642531186132792479707254710555058358276447269422975279132077344231420846096615551243 (-693726227438142913460481/178250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3379399074237052900427637505517076238862520804058044412833914973661106203919194608789514223096369426320845320407946990493293403046300894756590396193774480732614252594139830110199655830504016323397137055000002924618482331224781780249718632807739659 (-1387598160369747441184917/356500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379137693280670139088983245264938760113739486872243077351737052836293680223777214562726274718145250229625966986815935827768181707789457117474643077364303925004623939757939519876928962287352525500537905866692265445443271892056852327016787980034179 (-693745422535148639684607/178250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379363989020486083771519761987950133938280966442698390778549479359901138962768844672671881638320515723552071459055269016200176397331739596173160435278682100419019280683454867279481967475671275283773450800964503046435314301525263474581401081479299 (-1387583778987256184496411/356500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3379471562847078416445083433050388441083298142348196580047517454171211163394042270893805990929271251628171410808441889121284562894019575639612127537103987903687343174806776255166383242465710255249442892810332286439300031920308127043795034092417294 (-1387627924534065066598047/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379394802540306299045312262641427173281794494424125964944740364810166709952406081944539584474100300009036012890064133555799217930547254768919916350377601408372638310142785685865441710923893856921364331101677328860356022633676299999219144393916544 (-693798201706393737707907/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379448146655769492305692814276004816382940183907864851509917047827139745167358875633699868098580730667214793588257140852967931309057335489181090936860635172857276103630414751958162777636694163747130239856945843049757735769429128412046981045498129 (-1387618293855255024598323/356500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3375212368628077110581083803343388926274647680028418103544121726250432318265242762908228169644505972805470862435592891442216347225781771452353130576378768173717951124637648282141475430805599095077986440239413241561808677330769184656629748308017280 (-173234883122970633712359/44562500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3379079374201313406699465049746310877105626868459800218599297102665908916646226045397006698420203068789227331434089916383691462733123913758965750145370271910755646859538443437906558973947741656850117436347670242218087209336186774376899622390149248 (-1387466891362996676484213/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3379420745283959198613750711858059728574637987436488540711498891010672033377712234929906779899989734231308565943196991231639384492487300681138043891446711849636027077282851493143031078494599865422688570514555128128938493777608296047779743058964742 (-27752140871972554401/7130000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379456429579947978120950592711269470016149962095257899829817559335756781876791893264858583624550365336966670405537914677214003069335190682624294240721771062811913072314119919525148509273691847439574134636814227190969801893788283162032350386487427 (-43363179131260236672393/11140625000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379009412143631094952167437972345419826276978824701234029898127401017210725684369025509700241612395561711780346268913000894617959061818330128235817262808307562235475761997999062046107357048110382904400692852482349760881805669527083865310918402178 (-1387438201103076188815083/356500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3379402851042102528092219080349998958823572951826447970479155190591894472101248431926388643347511351037981595396846199677636914049886922024846588340280424288371315714897908658902116921166439101799568297704206750189617617145896136351205144462700822 (-1387599714153195220234917/356500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379164313244538687271935289472050597433051153474231873348458634854434714082236183709764777065896798519097221988262820598481366638186383745456383233696124738809597421803347348678762995655682141926064271005729709411761210283343445951602200107888918 (-1387501776168335006904297/356500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3379468984200871908230583924997489227696630555109448813834063836607104715285272167168758197295009720519634674985261248998984062424243169847137877522683338480390942305552838562697686148798350823379149058985430722878238450547746926858110051073392770 (-555050741313964933078353/142600000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379386519616127993647960473617829599810414673047748363534617428321257394446481210618946194671324643784070805498713079734021224968814142394588820607669594800160268685471683256295046591974364777295789564812230505387507539634892578393923772818399360 (-555037198709793562072989/142600000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3377412214311505092034150494609853923315105611551478318673065812065737375018368525136972394660299505802788678749504522939300379217531131648861386522485447961453786010750050143115257416239322711780943055007265471931489548570234640122236851499196546 (-277356465525955179882483/71300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379193303479163057446247351093891551032770521900826400612579281160596262878431031232993218908913634096096999609714102983408137138634436624142457713625031703925056837945787029730133479828561064851283337957931651348626632478810137482340509694808194 (-27750273294991377003/7130000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379442390283934649427589073441091122388020912249116971060644721581445365857739989571964667045826885866139094374706940672619944126112462131621430416286459557045887592280510201934680824743037097794077027288547402893180782807694760618950156545564802 (-138761594332824898240887/35650000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3375133290144411870711527078386455022652262860442176881955666564961624835623511534798009751672522396711832079338689140749647293559414994207200184927053796233977710690830092912672227402458920114946927010226069906798856337791453705966376305458958464 (-2165385341717384252931/557031250000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3379038662847568907431604373519624450350900164224638508942250370678231459999018688019421285321557774946009086726645649551238962925679066922994954697466854518131908773171277743551679769072583064676422960872263384321304449757845546093473888389304448 (-693725081040338932546287/178250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3378228056296140733956081793990508591178209150893700523601562195946987846694076165540898273925606157850165842993608933815188677665654417333706816014840511927024923991317440562892806645126364689434993933069496228808309260148141104470626446797475970 (-173389668031433280755313/44562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379351564634218140211393276765507781443238006935458286102263481133389189191499001451011460610039839337171622387307612055122741809525781322281022247972054396189004821880496053838161362807301853459119103617834079195293561790902534322225772941631618 (-1387578654385112612930277/356500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379332602468174787764757843500180103798757545779993496364056882915457671123441407457270160029891242539835338258032107991231697201611825288664355054848980379880991022955974304591005793026147733444820010367363679675162032874843159285240620746879264 (-1387570883025384590330277/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378664003786621948556247012924443546480734267758661415042411574601483576660939597978821474850943122499324041531363107223772804844664689918776469125098336317787054462592986095242833598227553671385313228639684589891659506372955036223997676732887328 (-2167650545584575171399/557031250000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3371356042296705386815274678296813829654592581605833149401341308794560355860332957461319053654285152758263767379366220589691030033931967511561366007088253033114910313521217912553691305917474716334646103385817770596470193646679573007558630319399040 (-1384295651374138560018867/356500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379235499507995745974090568437716001298803288264777428189493208591108415803221196335933075140679855731194978970477542745717506648732083137373084286466396679052967186165700393674147139367112117424405884336081607659482881439071675981716656664686723 (-86720688594484047251139/22281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379272303822033841394633748247325201067871581029264338670833161974225625078774360553233019525700147907687366754175644226586653816130970336515164297439143964583933356412223058452176300749947870603420860752340217052103475626059126918113619353612576 (-13875460976388964023/3565000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3369037630981642093530634225224679491025967252792957790821011110087777047443166228084504467881902310957801859332973307223551104241285880769267231681532565744907185371693689736785315716367412876598073269419884027083632140449526920477711958127837312 (-691671852740862505135443/178250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3376004221388912523136284117703835360547217844471651028294482067322731951654003483930928343958754686016960847777334570051213080780800403651190228396330962213807552996808177882171312183650518989320851490301705440158515673794885366298531214279893122 (-693102109079637905589819/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3374513321083742217570921897356056924345432285347409070479737129491223252054732450994813179468408465198383613943856333746634433686868768123866653086034356897727137371586097833068448551896272955329255009789601885450491929737016239366933999156801801 (-43299751410521518371357/11140625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3364066131330233984886503678729847577839825127947963639542025630003611062384571745866532842807913347580217877108255921296764675522411478029984665590265356266308015565943013455686805034550837797704108290728283198547993827732305062089462474397204610 (-690651202942436833594641/178250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378455602288662898758186889187610261189162187289967477583002817036429254661689236264327271774041134250589951688527744879842092347595111280887281472803100448394199564248765365503379639384063885577997350998362580802599465692225743569128151069458560 (-693605379588595583781531/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3373985974911054785860954277684087641942684776671133155263260306462799273883570402208269833570391106202446022122938413120818316768015164190032466059538116328479147701464085778662559521223029466631922186607482239217793995546826899292971565472723072 (-27707510549267205849/7130000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357786685019657411346957130336872981702295627498733630329698705733215211904166642137270323551089462253746747021693995249588330950021849878795678728553727543456359558817390002173720788714365862265324410221077740283420437437561885090355224823476352 (-689362001110098558410181/178250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3378812445248547771765195664168527782013115609007568127641518194527860805053410666068888139057783722217179634200807615843802055141074469013202964863762444131241641951801991358451746089353711140257780984347859114573351798506898663364333438303547683 (-346839321022504259139819/89125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379327288894173948185882991623137065255959207730301807182615732435960877812923474543055536024631497784750697282895068403805548465775901174142095793053531304642589397181131437974629231894328533450288190840067770912083083609054059350647074566615170 (-346892171538479177514819/89125000000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (253/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤212) (j : Fin n) :
    Fin 212 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough212 : ∀ j : Fin 20,((model_packet2.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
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
  by_cases h212 : j.val<212
  · let offset : Fin 20 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough212 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 212 41 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3378993210952313738863227537492752767672501647076277194767739923398371062221567161721739221949785444204294859459738372260107252419724969425734941631264021283798812793453438631072525382499643606559721768764206987835359790618518794594585112970489985 (-1387431507922514059984917/356500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3379386832179304471620770438589728638722213671270101731089552780041734035965255616609811649848884222388475148699305111556945378429506820397200609621600866556260272655965301292304726014633295288195558909411994772060493954677003834396235740761989249 (-693796566494791908034917/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379459372883193325077682950197317449722361376264374085262258666401800548390153196908680254422798212293443328831182221945840040509007663812326526149238245309219267291002510096809120049587203141579636222476360590680332058302603358349618676830453889 (-1387622928077392458784917/356500000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model_packet2 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 212 41 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3378889622306222036302594509101750161706547734502006729612672590171112681192432129842586800362060356105527627181146168953310313668706846203526249077700118879197520812982104477335243365802105404660840117458866495294986691625752328187996016796385409 (-1387388964949686011884917/356500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3379381753027685558131423475429641327996392909893464273247974020182384525584374493348243705385652876183935162333066574470085299663855768492366861238214189299263379287382794763644845259914512883212063463676584599984580967384458114034355222988599425 (-173448883026323779304823/44562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379457705879585617961850842185456730972395384061471898248177480685516398390770420890235957916605370045732241026558440622898360100019700078665909129160202694506465787639856573641797862940579106148076697632189493813926139384437516652937513372844161 (-277524450784332625333209/71300000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model_packet2 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 212 41 1 :=
  .split 0 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379422021583596668297638455221765111756390479345054085894644675141557483296475848010062417807321617331087311117199175896958869391282457609465319032890172927159839050350308942532340077712684294156112967174560523131935057831554043073867758315085953 (-173450944746347168201427/44562500000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 212 41 1 :=
  .split 1 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 212 41 1 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379266521403267890890086227291018555913759058925096509025046705344297346301478716945501015963034381436766902988171601389516663676161804665400938385798773586945480880278718858955110226586628739101434761579061319841526014733204978953562082957885571 (-693771869447121067909917/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379266521403267890890086234351001776404174693990721327688501085542727996037609985140964271328437029539969526301473705508964205257416450251351557303448506586888216194994571635213895047085877188863783668887573463815916891437962093958022195877265537 (-1387543715376512472803667/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3378830626006649504870089637168729635855987987143486360480225979705638255211739081965553607464666318108941660552731953569590751773584175671928533151874698691646171420565370314013718622572318825861750541571417446172048126421146911730185736789377153 (-86710296986535133120839/22281250000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 212 41 1 :=
  .split 2 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3371214841881702880182282091209754993217286702584785886929945621536932259110246781590783289454998875555400818095631711809593058198914390957106850221675881547740675707234522279687091244014390258062619648279740916396260694029494229374151970185359621 (-1384237678938002273652291/356500000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 212 41 1 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379461065933733180465645952974556050229435255439048935086059175325987337212109529191559649162706197101850840945554461336856386616528782421826606337238036885261792853373816297562070394178850122999706815602679849757148476898377871504955113697349761 (-86726475391784650702089/22281250000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 212 41 1 :=
  .split 2 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379130035482845008199895666473006576185216554235717160859173478229224731136980884574922046965972321531815713482756994829380493473107211543564503933469399209424301205174970453628198060167365507125272685666714892185101122926531859308976828831490179 (-1387487693494030782873501/356500000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model_packet2 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379044236890883797618110698057959650551988311768362629924239478800613679785680725660586381628686850550054570046504746798152636239705649555817190173470516836493844642531186132792479707254710555058358276447269422975279132077344231420846096615551243 (-693726227438142913460481/178250000000000000000000:ℚ) true)

private theorem packedTree12OK : packedTree12.check model_packet2 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379399074237052900427637505517076238862520804058044412833914973661106203919194608789514223096369426320845320407946990493293403046300894756590396193774480732614252594139830110199655830504016323397137055000002924618482331224781780249718632807739659 (-1387598160369747441184917/356500000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model_packet2 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379137693280670139088983245264938760113739486872243077351737052836293680223777214562726274718145250229625966986815935827768181707789457117474643077364303925004623939757939519876928962287352525500537905866692265445443271892056852327016787980034179 (-693745422535148639684607/178250000000000000000000:ℚ) true)

private theorem packedTree14OK : packedTree14.check model_packet2 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 212 41 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3379363989020486083771519761987950133938280966442698390778549479359901138962768844672671881638320515723552071459055269016200176397331739596173160435278682100419019280683454867279481967475671275283773450800964503046435314301525263474581401081479299 (-1387583778987256184496411/356500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3379471562847078416445083433050388441083298142348196580047517454171211163394042270893805990929271251628171410808441889121284562894019575639612127537103987903687343174806776255166383242465710255249442892810332286439300031920308127043795034092417294 (-1387627924534065066598047/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379394802540306299045312262641427173281794494424125964944740364810166709952406081944539584474100300009036012890064133555799217930547254768919916350377601408372638310142785685865441710923893856921364331101677328860356022633676299999219144393916544 (-693798201706393737707907/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379448146655769492305692814276004816382940183907864851509917047827139745167358875633699868098580730667214793588257140852967931309057335489181090936860635172857276103630414751958162777636694163747130239856945843049757735769429128412046981045498129 (-1387618293855255024598323/356500000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model_packet2 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 212 41 1 :=
  .split 1 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model_packet2 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3375212368628077110581083803343388926274647680028418103544121726250432318265242762908228169644505972805470862435592891442216347225781771452353130576378768173717951124637648282141475430805599095077986440239413241561808677330769184656629748308017280 (-173234883122970633712359/44562500000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model_packet2 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 212 41 1 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model_packet2 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 212 41 1 :=
  .split 2 true packedTree13 packedTree18

private theorem packedTree19OK : packedTree19.check model_packet2 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 212 41 1 :=
  .split 2 false packedTree12 packedTree19

private theorem packedTree20OK : packedTree20.check model_packet2 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379079374201313406699465049746310877105626868459800218599297102665908916646226045397006698420203068789227331434089916383691462733123913758965750145370271910755646859538443437906558973947741656850117436347670242218087209336186774376899622390149248 (-1387466891362996676484213/356500000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model_packet2 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 212 41 1 :=
  .split 0 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model_packet2 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 212 41 1 :=
  .split 0 true packedTree11 packedTree22

private theorem packedTree23OK : packedTree23.check model_packet2 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379420745283959198613750711858059728574637987436488540711498891010672033377712234929906779899989734231308565943196991231639384492487300681138043891446711849636027077282851493143031078494599865422688570514555128128938493777608296047779743058964742 (-27752140871972554401/7130000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.check model_packet2 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 212 41 1 :=
  .split 1 false packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379456429579947978120950592711269470016149962095257899829817559335756781876791893264858583624550365336966670405537914677214003069335190682624294240721771062811913072314119919525148509273691847439574134636814227190969801893788283162032350386487427 (-43363179131260236672393/11140625000000000000000:ℚ) true)

private theorem packedTree26OK : packedTree26.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 212 41 1 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379009412143631094952167437972345419826276978824701234029898127401017210725684369025509700241612395561711780346268913000894617959061818330128235817262808307562235475761997999062046107357048110382904400692852482349760881805669527083865310918402178 (-1387438201103076188815083/356500000000000000000000:ℚ) true)

private theorem packedTree28OK : packedTree28.check model_packet2 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379402851042102528092219080349998958823572951826447970479155190591894472101248431926388643347511351037981595396846199677636914049886922024846588340280424288371315714897908658902116921166439101799568297704206750189617617145896136351205144462700822 (-1387599714153195220234917/356500000000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.check model_packet2 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379164313244538687271935289472050597433051153474231873348458634854434714082236183709764777065896798519097221988262820598481366638186383745456383233696124738809597421803347348678762995655682141926064271005729709411761210283343445951602200107888918 (-1387501776168335006904297/356500000000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.check model_packet2 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 212 41 1 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3379468984200871908230583924997489227696630555109448813834063836607104715285272167168758197295009720519634674985261248998984062424243169847137877522683338480390942305552838562697686148798350823379149058985430722878238450547746926858110051073392770 (-555050741313964933078353/142600000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379386519616127993647960473617829599810414673047748363534617428321257394446481210618946194671324643784070805498713079734021224968814142394588820607669594800160268685471683256295046591974364777295789564812230505387507539634892578393923772818399360 (-555037198709793562072989/142600000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3377412214311505092034150494609853923315105611551478318673065812065737375018368525136972394660299505802788678749504522939300379217531131648861386522485447961453786010750050143115257416239322711780943055007265471931489548570234640122236851499196546 (-277356465525955179882483/71300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379193303479163057446247351093891551032770521900826400612579281160596262878431031232993218908913634096096999609714102983408137138634436624142457713625031703925056837945787029730133479828561064851283337957931651348626632478810137482340509694808194 (-27750273294991377003/7130000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model_packet2 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379442390283934649427589073441091122388020912249116971060644721581445365857739989571964667045826885866139094374706940672619944126112462131621430416286459557045887592280510201934680824743037097794077027288547402893180782807694760618950156545564802 (-138761594332824898240887/35650000000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.check model_packet2 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 212 41 1 :=
  .split 2 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model_packet2 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 212 41 1 :=
  .split 1 false packedTree30 packedTree33

private theorem packedTree34OK : packedTree34.check model_packet2 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3375133290144411870711527078386455022652262860442176881955666564961624835623511534798009751672522396711832079338689140749647293559414994207200184927053796233977710690830092912672227402458920114946927010226069906798856337791453705966376305458958464 (-2165385341717384252931/557031250000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.check model_packet2 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 212 41 1 :=
  .split 1 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.check model_packet2 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 212 41 1 :=
  .split 2 true packedTree29 packedTree36

private theorem packedTree37OK : packedTree37.check model_packet2 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379038662847568907431604373519624450350900164224638508942250370678231459999018688019421285321557774946009086726645649551238962925679066922994954697466854518131908773171277743551679769072583064676422960872263384321304449757845546093473888389304448 (-693725081040338932546287/178250000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model_packet2 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 212 41 1 :=
  .split 0 false packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model_packet2 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 212 41 1 :=
  .split 2 false packedTree28 packedTree39

private theorem packedTree40OK : packedTree40.check model_packet2 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3378228056296140733956081793990508591178209150893700523601562195946987846694076165540898273925606157850165842993608933815188677665654417333706816014840511927024923991317440562892806645126364689434993933069496228808309260148141104470626446797475970 (-173389668031433280755313/44562500000000000000000:ℚ) true)

private theorem packedTree41OK : packedTree41.check model_packet2 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 212 41 1 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model_packet2 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379351564634218140211393276765507781443238006935458286102263481133389189191499001451011460610039839337171622387307612055122741809525781322281022247972054396189004821880496053838161362807301853459119103617834079195293561790902534322225772941631618 (-1387578654385112612930277/356500000000000000000000:ℚ) true)

private theorem packedTree43OK : packedTree43.check model_packet2 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 212 41 1 :=
  .split 1 false packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 212 41 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3379332602468174787764757843500180103798757545779993496364056882915457671123441407457270160029891242539835338258032107991231697201611825288664355054848980379880991022955974304591005793026147733444820010367363679675162032874843159285240620746879264 (-1387570883025384590330277/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378664003786621948556247012924443546480734267758661415042411574601483576660939597978821474850943122499324041531363107223772804844664689918776469125098336317787054462592986095242833598227553671385313228639684589891659506372955036223997676732887328 (-2167650545584575171399/557031250000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 212 41 1 :=
  .split 2 false packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 212 41 1 :=
  .split 0 true packedTree27 packedTree46

private theorem packedTree47OK : packedTree47.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3371356042296705386815274678296813829654592581605833149401341308794560355860332957461319053654285152758263767379366220589691030033931967511561366007088253033114910313521217912553691305917474716334646103385817770596470193646679573007558630319399040 (-1384295651374138560018867/356500000000000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 212 41 1 :=
  .split 1 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 212 41 1 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379235499507995745974090568437716001298803288264777428189493208591108415803221196335933075140679855731194978970477542745717506648732083137373084286466396679052967186165700393674147139367112117424405884336081607659482881439071675981716656664686723 (-86720688594484047251139/22281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379272303822033841394633748247325201067871581029264338670833161974225625078774360553233019525700147907687366754175644226586653816130970336515164297439143964583933356412223058452176300749947870603420860752340217052103475626059126918113619353612576 (-13875460976388964023/3565000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3369037630981642093530634225224679491025967252792957790821011110087777047443166228084504467881902310957801859332973307223551104241285880769267231681532565744907185371693689736785315716367412876598073269419884027083632140449526920477711958127837312 (-691671852740862505135443/178250000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 212 41 1 :=
  .split 2 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 212 41 1 :=
  .split 0 false packedTree10 packedTree51

private theorem packedTree52OK : packedTree52.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3376004221388912523136284117703835360547217844471651028294482067322731951654003483930928343958754686016960847777334570051213080780800403651190228396330962213807552996808177882171312183650518989320851490301705440158515673794885366298531214279893122 (-693102109079637905589819/178250000000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 212 41 1 :=
  .split 1 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3374513321083742217570921897356056924345432285347409070479737129491223252054732450994813179468408465198383613943856333746634433686868768123866653086034356897727137371586097833068448551896272955329255009789601885450491929737016239366933999156801801 (-43299751410521518371357/11140625000000000000000:ℚ) true)

private theorem packedTree55OK : packedTree55.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 212 41 1 :=
  .split 2 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3364066131330233984886503678729847577839825127947963639542025630003611062384571745866532842807913347580217877108255921296764675522411478029984665590265356266308015565943013455686805034550837797704108290728283198547993827732305062089462474397204610 (-690651202942436833594641/178250000000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 212 41 1 :=
  .split 1 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 212 41 1 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378455602288662898758186889187610261189162187289967477583002817036429254661689236264327271774041134250589951688527744879842092347595111280887281472803100448394199564248765365503379639384063885577997350998362580802599465692225743569128151069458560 (-693605379588595583781531/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3373985974911054785860954277684087641942684776671133155263260306462799273883570402208269833570391106202446022122938413120818316768015164190032466059538116328479147701464085778662559521223029466631922186607482239217793995546826899292971565472723072 (-27707510549267205849/7130000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357786685019657411346957130336872981702295627498733630329698705733215211904166642137270323551089462253746747021693995249588330950021849878795678728553727543456359558817390002173720788714365862265324410221077740283420437437561885090355224823476352 (-689362001110098558410181/178250000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 212 41 1 :=
  .split 0 false packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3378812445248547771765195664168527782013115609007568127641518194527860805053410666068888139057783722217179634200807615843802055141074469013202964863762444131241641951801991358451746089353711140257780984347859114573351798506898663364333438303547683 (-346839321022504259139819/89125000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 212 41 1 :=
  .split 2 false packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 212 41 1 :=
  .leaf (decodeClippedLeaf 16 3379327288894173948185882991623137065255959207730301807182615732435960877812923474543055536024631497784750697282895068403805548465775901174142095793053531304642589397181131437974629231894328533450288190840067770912083083609054059350647074566615170 (-346892171538479177514819/89125000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 212 41 1 :=
  .split 0 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree64 from rfl]
  exact packedTree64OK

private theorem numeric310Signed330BoxG0S9Grouped4Support16 (p : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(253/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (253/80:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N128,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG0S9Grouped4Support16 (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9222434667/3921500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((81904297/71300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(12450515990653/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)=(12450515990653/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(1415364768719/1000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)+(((1703131696537/10000000000000:ℚ):ℚ):ℝ)=(1415364768719/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (253/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12450515990653/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(253/80:ℚ)) ⟨12450515990653, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1415364768719/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(253/80:ℚ)) ⟨1415364768719, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG0S9Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((589305113/517700000:ℚ):ℝ) ((6161053713/2588500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((887355589/778100000:ℚ):ℝ) ((9237751389/3890500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((81904297/71300000:ℚ):ℝ) ((9222434667/3921500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG0S5, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG0S6, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG0S9Grouped4Support16⟩

#print axioms solution
