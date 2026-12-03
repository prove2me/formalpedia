-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Off20MaxS2_Box330Off20MaxS5_Box330Off20MaxS6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T19:18:11.863019+00:00
-- url     : https://prove2.me/submissions/fb82e2b1-cd9b-4985-b65a-eb3b2715e8ff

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

private def supportWords_packet0 : Array ℕ := #[852474892231630896937001103942325658939805574221761390321526953048031908360063643041622286203161830112277894195153804989761424011172868864553268660117157698270330922495092092899893701669150588547186449193238448305414415883838406179412513618621810311160848630403236475647257929708958226141032842361641798500700541310812685431538601159044463705066447164343838829770059936743937381221192499310685373785983919446139905,
  852274931274765853008117351608541578680336614147246782100247776256685826044694977890976505739201904472054364100650833830196366971081405756546093270921498560755415333499959286539803256924454584018572381742527588394710091539471900953759329776962796123158984629096599792819414766115748893077875894920200167225724764317135662659188397860383703669069410478959231326421958418699573670016879165560787431652201243726351128,
  854542746220303376912856233661527313198792180082591683556702510170290514940673651860671503038070085803099791476070947613979802542842065535561741562897499102811250103362904349096399754691458474106723655037356944933959142910870728062218383811996455138081581458733421961977255526852061455485998428493633202230706572013311821690386965491045066717511882666532472299483391564844193138566391732501587693644409195413793328,
  919626581068923865620070483348098161821043573497133758011295596687967121341766921464348075430042093575519952846721785669527070385083116689762344959665892106032300081490056948635682424322068970553360186458300739761296992434136531890151352263543636093390791141912191533350126720859975013650839987192275380262435227387732294464584781025883459208038428589583459502107950528038392446598593829476257196730860246062340856,
  930158230788242463367904159785450076555876490209733549836370137097965936289900028900424671743721609973958213108907223006804107614210545391939011125746341605634674507702043482084234127173016332890095533344872026958591963781418874918609384059554138694079681769387079154419108682527321946183841246314683770711509793651599633834627294562271671535958966968807403843454758646667639243013587672215363320214581678261029327,
  989652459651578646578224247292934244414432554787866247465344257469060867135504548352693058133999314959479597050361208889446013780497358826796146631628019135199503339031104848442925083978561872192512886984055008527055826722805679388508849044837850481657982560240587087260307144548618461872055665107693301339159079388257280041872276056508054352469119213851855706307785629090252893593267995681449357884213674612033161,
  909918188931042869623175884976853582909079111480805605886235742606432222057354941427863026232604187268488840581012964082078400070703441837749012933595491628701389738305226504235895448386301792109557721766662405278086412626724166090822284380559508383864970446434523289327027881733740113622594522317840448536435709142253147986996927718713518749317361631242176670268414916506219449418205522463651237086460146426923929]

private def model_packet0 : ClippedChartReplay 64 112 17 1 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP251D80N64 (by decide) (251/171:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005573/10000000000000:ℚ),(77071/20000000:ℚ),(77071/20000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967775518073/10000000000000:ℚ),(1481657/50000000:ℚ),(192481/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005573/10000000000000:ℚ),(88383/100000000:ℚ),(77071/20000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9980290580573/10000000000000:ℚ),(1962109/100000000:ℚ),(88293/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(624767990297/625000000000:ℚ),(85291/12500000:ℚ),(88373/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000005573/10000000000000:ℚ),(77071/20000000:ℚ),(88383/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(312268019521/312500000000:ℚ),(85281/12500000:ℚ),(85281/12500000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998143923933/5000000000000:ℚ),(85291/12500000:ℚ),(38531/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998143923933/5000000000000:ℚ),(38531/10000000:ℚ),(85291/12500000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9942745394447/10000000000000:ℚ),(3964519/100000000:ℚ),(88063/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9964071491587/10000000000000:ℚ),(370371/12500000:ℚ),(68163/10000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9980290580573/10000000000000:ℚ),(1962109/100000000:ℚ),(192481/50000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9942745392867/10000000000000:ℚ),(3964519/100000000:ℚ),(191981/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9967775518073/10000000000000:ℚ),(1481657/50000000:ℚ),(88293/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005573/10000000000000:ℚ),(334867/20000000:ℚ),(77071/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9967775522591/10000000000000:ℚ),(1672633/100000000:ℚ),(1481657/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(334867/20000000:ℚ),(334867/20000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 112 17 1 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314235538534695126345671104443681975312294059202731827342095040280936581003593396239180461271652577397352410184807835334842098059094440954223327619491588886173729621258797274107689924868262082290489970978315225514250651184754657079447952325890304 (-59167029692868264241157/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302101002519559846064660008482675008904704918375183014638821060616771972147870891202388926232450135665910799895112197199154865849504430842056925117857739890583356199916963112866487357278905232772996310203031991470396662275633360208772173745610881 (-29475199321323383852593/7750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313766928192265125629522486590467654369999766057416144765215266640111620440976898732178730271926148827587157862867190866246166441231916083760727096839512546231869948633456552385776385889397700973842254856464593624294862183365838079484121786146944 (-59158664031791142271343/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303275849359383985723805281715202390267236763038815351159510278647641756645721299234603977299587543360823397537881394877106973729549951326831718069634819587071207407799344184947033684322719728079279501120156684999667669587323398871963646372106497 (-29485686233229481202593/7750000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3312975257759949338426033257684968610941340933657101403720729200177229909145076482279899327280383350362695016741840726253098799020304783643331978970294881751957933748609692980182423140605910795941304557505948594790663070102894007875401597559017601 (-59144531512925575998471/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314084205863386313197205003896695488295959485793545764281222329745633946000578389847103387698657967869205120649200002352590109986686614782452175932398521244440901915900553909230109791132003967304371113325110067100212353687206016758157474534019332 (-29582163610139240528657/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313998042614386569491003235618092662706712682278699832994944020041249899118166711294231999879965196498189312191211521041816592347193664612460925918355963259716533648397641587716554720600758065139822335907845297863289949338875460722854270517035138 (-59162789230726915666157/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313553629871207163065921680270164841751070148891344385978965600007462956109936502556369907717137906481309242349768235770244441096313561660035191332503470147693025036545162949719100575405026650163034480099855718090934087148263223998126796210458887 (-11830971132659351024349/3100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3311713049512281736297898526018002470395145972158085979593951726473350419730869082548877608066166219708478681000953357833465020093694040018357894873969924721152061641400295000385212957131279215088707653829849408495995183899632710287497936153104640 (-59121996549459886368663/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3306918799228903378869305873499688641532573271613869927428158402074912081746123696787179528008949002222085321530808216846024551416022019501464071200564907169171701125499853986713591014198649147191434173270322067571176306724778951464064620616503552 (-59036409958167043935597/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311177941354043057006487957843852944504811180623144777049707140496367498204209247503410903725794043881328223452770472776761545184518366658643787803067003227766131397146710857400479873649352816912455542075744367944200004515780024366931089916711168 (-59112443759775035748471/15500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314202927776608756251934493173231676934989601112324914227197742282424468551870733337241422836884864934312877985802868697963790818399520196090004906923868364054855953030805003646125890534966556581056561215433235729313370377102409245212084617773184 (-29583223492464679571343/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313551572163628220301348797759725389326153019491222570619018768986431462202295638512742845563648475675104696720479925650534233459409404072937246220837559629095462532702192536310965280715134966750492854093537386657427449354458806488148376757489931 (-59154819083997018116157/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311901264638421895670221714228743331374730784933911520809142145530911323180030248122130316244655751762220004168448055588530632774583932513274686021700833627847080798426896240097716863180546300555606760147084621701824985445722919056340998991401227 (-29562678823703417321067/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312712131659164489366858046318110059218661331082122857735904710872523831104345619811075137520942114501634097813430240570688227814176443927338308322465491501911325437270243644604098226636786550384827928193757920448615606489846735399411860382150784 (-59139832617050208496343/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307116208921820498200680636069460151648455452703491583909535365609695862052278459185995147994849786466537972623554389871668440638284518544912830727392481009424156550272626478981812897740451217590399402810952939508277952102823620327490672654831873 (-59039934046935463701903/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311272700090397369493949862059362100647407345822718362173655882507541444741302587538173877665118408817623945794164018657558025757941551249230017462266556592770284679059226675232295210698697634713682151347603738108761164491325222851009307843514625 (-59114135304564940596343/15500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3313969833787703256269256197566758279423370380878788059456574850869188375450932711672914831261135458045620417864311662235184522669652344970532877799271500992098653174611822835456021637767540847626935795234981115895568566133491113004703830573076750 (-1183245731790537111/310000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301478428765752056805128367142660098518391054761730250300644091414778542305629358247479065026631114855788535717646570732603891734305912508977054148666193878840750756441081556301317581474846228724141488447989065499280063935262517264252163620098318 (-589392852958663461/155000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3312948012669727340349112650364105398378298554573716644596430095352428127419895764168240617480046312727308790179489076211783730983574112639660544997143412976437175978592094186048176119503130134166867703827393210406837182587912406364135872803401858 (-14786010875924754860369/3875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313069469510744925418030024114373805137830957850794586488385310381516478554725021387440668506112236944462861336111448720233974451529898616263752121900135009538197255032206532733301503514295663304421575174837659033863015578202883033808311754387586 (-591462128100526749/155000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3311283040722154660792218825343484717684599422112738425750313375561165579100922346694828632970011624443944535568481720152278173372833066500421742280485259004310223048550077741939151079535524367136591660125404293506519138970005065038825215449870466 (-59114320895183980653657/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3312352605865347993750933869515272791038676884764776239828229452941917097020637883769965981528077005316235126997063370955204482444169505849193830197583567578980901686307754669911929372352292984183562718236702622011232848107359761043523974994133122 (-29566707828846651675319/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298680701819462927585836815377222386191689705617453025026380838085373748103044499646835931151962949836261363514606715028856975234200387247982251552865564032892885728248540337622802759906382928629714930662476070046928701045303890680325410653245570 (-58889339045645246800319/15500000000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤112) (j : Fin n) :
    Fin 112 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  decide +kernel

private theorem supportThrough112 : ∀ j : Fin 48,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP251D80N64 (251/171:ℚ) := by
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
  by_cases h112 : j.val<112
  · let offset : Fin 48 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough112 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 112 17 1 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314235538534695126345671104443681975312294059202731827342095040280936581003593396239180461271652577397352410184807835334842098059094440954223327619491588886173729621258797274107689924868262082290489970978315225514250651184754657079447952325890304 (-59167029692868264241157/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302101002519559846064660008482675008904704918375183014638821060616771972147870891202388926232450135665910799895112197199154865849504430842056925117857739890583356199916963112866487357278905232772996310203031991470396662275633360208772173745610881 (-29475199321323383852593/7750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313766928192265125629522486590467654369999766057416144765215266640111620440976898732178730271926148827587157862867190866246166441231916083760727096839512546231869948633456552385776385889397700973842254856464593624294862183365838079484121786146944 (-59158664031791142271343/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303275849359383985723805281715202390267236763038815351159510278647641756645721299234603977299587543360823397537881394877106973729549951326831718069634819587071207407799344184947033684322719728079279501120156684999667669587323398871963646372106497 (-29485686233229481202593/7750000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 112 17 1 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3312975257759949338426033257684968610941340933657101403720729200177229909145076482279899327280383350362695016741840726253098799020304783643331978970294881751957933748609692980182423140605910795941304557505948594790663070102894007875401597559017601 (-59144531512925575998471/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314084205863386313197205003896695488295959485793545764281222329745633946000578389847103387698657967869205120649200002352590109986686614782452175932398521244440901915900553909230109791132003967304371113325110067100212353687206016758157474534019332 (-29582163610139240528657/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313998042614386569491003235618092662706712682278699832994944020041249899118166711294231999879965196498189312191211521041816592347193664612460925918355963259716533648397641587716554720600758065139822335907845297863289949338875460722854270517035138 (-59162789230726915666157/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313553629871207163065921680270164841751070148891344385978965600007462956109936502556369907717137906481309242349768235770244441096313561660035191332503470147693025036545162949719100575405026650163034480099855718090934087148263223998126796210458887 (-11830971132659351024349/3100000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 112 17 1 :=
  .leaf (decodeClippedLeaf 16 3311713049512281736297898526018002470395145972158085979593951726473350419730869082548877608066166219708478681000953357833465020093694040018357894873969924721152061641400295000385212957131279215088707653829849408495995183899632710287497936153104640 (-59121996549459886368663/15500000000000000000000:ℚ) true)

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 112 17 1 :=
  .split 1 false packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 112 17 1 :=
  .leaf (decodeClippedLeaf 16 3306918799228903378869305873499688641532573271613869927428158402074912081746123696787179528008949002222085321530808216846024551416022019501464071200564907169171701125499853986713591014198649147191434173270322067571176306724778951464064620616503552 (-59036409958167043935597/15500000000000000000000:ℚ) true)

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 112 17 1 :=
  .split 1 true packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 112 17 1 :=
  .leaf (decodeClippedLeaf 16 3311177941354043057006487957843852944504811180623144777049707140496367498204209247503410903725794043881328223452770472776761545184518366658643787803067003227766131397146710857400479873649352816912455542075744367944200004515780024366931089916711168 (-59112443759775035748471/15500000000000000000000:ℚ) true)

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 112 17 1 :=
  .split 2 false packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 112 17 1 :=
  .split 0 false
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314202927776608756251934493173231676934989601112324914227197742282424468551870733337241422836884864934312877985802868697963790818399520196090004906923868364054855953030805003646125890534966556581056561215433235729313370377102409245212084617773184 (-29583223492464679571343/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313551572163628220301348797759725389326153019491222570619018768986431462202295638512742845563648475675104696720479925650534233459409404072937246220837559629095462532702192536310965280715134966750492854093537386657427449354458806488148376757489931 (-59154819083997018116157/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311901264638421895670221714228743331374730784933911520809142145530911323180030248122130316244655751762220004168448055588530632774583932513274686021700833627847080798426896240097716863180546300555606760147084621701824985445722919056340998991401227 (-29562678823703417321067/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312712131659164489366858046318110059218661331082122857735904710872523831104345619811075137520942114501634097813430240570688227814176443927338308322465491501911325437270243644604098226636786550384827928193757920448615606489846735399411860382150784 (-59139832617050208496343/15500000000000000000000:ℚ) true))

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 112 17 1 :=
  .leaf (decodeClippedLeaf 16 3307116208921820498200680636069460151648455452703491583909535365609695862052278459185995147994849786466537972623554389871668440638284518544912830727392481009424156550272626478981812897740451217590399402810952939508277952102823620327490672654831873 (-59039934046935463701903/15500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 112 17 1 :=
  .split 1 true packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 112 17 1 :=
  .leaf (decodeClippedLeaf 16 3311272700090397369493949862059362100647407345822718362173655882507541444741302587538173877665118408817623945794164018657558025757941551249230017462266556592770284679059226675232295210698697634713682151347603738108761164491325222851009307843514625 (-59114135304564940596343/15500000000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 112 17 1 :=
  .split 2 false packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 112 17 1 :=
  .split 0 false packedTree7_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 112 17 1 :=
  .split 1 false packedTree0_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 112 17 1 :=
  .leaf (decodeClippedLeaf 16 3313969833787703256269256197566758279423370380878788059456574850869188375450932711672914831261135458045620417864311662235184522669652344970532877799271500992098653174611822835456021637767540847626935795234981115895568566133491113004703830573076750 (-1183245731790537111/310000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 112 17 1 :=
  .split 2 true packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 112 17 1 :=
  .leaf (decodeClippedLeaf 16 3301478428765752056805128367142660098518391054761730250300644091414778542305629358247479065026631114855788535717646570732603891734305912508977054148666193878840750756441081556301317581474846228724141488447989065499280063935262517264252163620098318 (-589392852958663461/155000000000000000:ℚ) true)

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 112 17 1 :=
  .split 1 true packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 112 17 1 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3312948012669727340349112650364105398378298554573716644596430095352428127419895764168240617480046312727308790179489076211783730983574112639660544997143412976437175978592094186048176119503130134166867703827393210406837182587912406364135872803401858 (-14786010875924754860369/3875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313069469510744925418030024114373805137830957850794586488385310381516478554725021387440668506112236944462861336111448720233974451529898616263752121900135009538197255032206532733301503514295663304421575174837659033863015578202883033808311754387586 (-591462128100526749/155000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3311283040722154660792218825343484717684599422112738425750313375561165579100922346694828632970011624443944535568481720152278173372833066500421742280485259004310223048550077741939151079535524367136591660125404293506519138970005065038825215449870466 (-59114320895183980653657/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3312352605865347993750933869515272791038676884764776239828229452941917097020637883769965981528077005316235126997063370955204482444169505849193830197583567578980901686307754669911929372352292984183562718236702622011232848107359761043523974994133122 (-29566707828846651675319/7750000000000000000000:ℚ) true))

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 112 17 1 :=
  .leaf (decodeClippedLeaf 16 3298680701819462927585836815377222386191689705617453025026380838085373748103044499646835931151962949836261363514606715028856975234200387247982251552865564032892885728248540337622802759906382928629714930662476070046928701045303890680325410653245570 (-58889339045645246800319/15500000000000000000000:ℚ) true)

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 112 17 1 :=
  .split 1 true packedTree19_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 112 17 1 :=
  .split 0 true packedTree18_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree21OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree22_packet0 from rfl]
  exact packedTree22OK_packet0

private theorem numeric310Signed330BoxG13S2Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (25/8:ℚ) (251/80:ℚ) (251/171:ℚ) supportGrid310SharedP251D80N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP251D80N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG13S2Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG13S2Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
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

private def supportWords_packet1 : Array ℕ := #[964130370209847817779935883752332000984304661300974149921942562935925240302984008532143363035293465523562172919988353191061015045593458736215691976504060190047785350038874049145104977257335410510132627168822576322597008011322690152209990719318559845976427120554714300289079645646720305175629223161526115497589234274415424760181257325685551085965863254266991934493581611783252288311064259419247146953124588018065036,
  921365946706833479763515578649907929971467246251684592183432146072934442817799497462944811071329385578799268529589504840660099238435023941594391387608882475164958528352404716274245272741490945538090331663678402294915783986200159374461447854089514818529161275686789375119099919183472484412051664994561601668794892125460482155314562566977540377280096297709416712521970341859046717288942927775343390153836447186289364,
  848049874497865409092946948077429597234698975440034845145920683952556255439544596766775106549020173444672933793810290901381345586237977708429851375037036332374463395092295673052287490365612802572402760514452771553487586596211685583341705241312656821320684554598324957673743434570350555893615518690157460044377246261826614818868861649653260113780586145775481329162932261870477461649531750352083094718715224990383402,
  396392081475520776665060414375238432227549121259185329368451406675990796333849573461374258470157514508176531118522781166799609031764986275462100231087311340145408786150600518723901222673127382700577628457955572937554807169172160487656996374021736594048657112123931542720830247565380098945932333186162725092329002958589542730753558987722284665667627248625535559748773900717922081647779074351663697361982978060590642,
  930276276994777082885965124688373234955885961616290090986688587839928008301731272020263819385170524619935864973633766010705716346272625662167267122067723776908350187877589091642912074052716549258168578416904243313057338235765983907979250757146624986432277634093686298680043638200909043744278204006839515605540369626553849169063819792824594141480457319396989203503687650749295703331491351628505898830483324561979173,
  930409682522681417399011636006000046187022955147405778933318484781120141942545680645368586652565584552324651500418026000193853541567842373728214795991623126653261438297819051762721347429755811873217607832400024369453089066649280626025581062346309944971959952895231072863183015562571386433542641615807812850152413199428594862414600981682096463836535004320991486233382681999498544944456681392002907508001095623988440,
  931691405766205611442530769710996150430876172964479929824472355698972196618486310031731914871098331706611505774650374606267117282031748705885441606557943625252472659169143218889856922889375119969475463123979832442407202031549701630414115825611266193447055692597697340337702684236441649566392104005479370707935881632188987899275391881955976201542843817576801268786517056491460960605780463967057519185113340508634162,
  838872468975582559141559704913040531075665795915076949867218527996287991972182466020911999762374685468977750760546799468484976129854580210746195174846688567183630698382640113404853372024072247444447165736585048846427330469591697068313442463955997838397188662236765303498433822186101823557674318460623188321107466445915974101882252979763694231036498855216177699065795625546306344103656030236794813652621885294634092,
  855762816855836634996258835652655463622993927578782493379935727728992586713590372736630838898267839353258346079213627972852500516686121375704723871497147387281885314229704580571784724588306525631260872126732736359293677489238138610117922249737181301138179966634191639789947535690189534437027391371565989656440958943409831294087874180776411007163278963170750818959050498335581377038782327680556722470427549006269189,
  908666803590322613593206843049721105933089252140519024351162496165010397562040053563371690058249833511302392683201295029676287970476843010681697022942728407138505875043705626685691016719344327262577276548124267256424327874506138104287904743639724293331169733910078047171074850202137808157714668182611882853808434066574960483849145240784171586508355113102478623234884170813274634808956819321749312582257152925688378,
  46953222663703126076285173]

private def model_packet1 : ClippedChartReplay 128 161 20 1 where
  core := ⟨⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N128 (by decide) (127/87:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000373/625000000000:ℚ),(78711/100000000:ℚ),(352233/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000373/625000000000:ℚ),(352233/100000000:ℚ),(352233/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996580970851/10000000000000:ℚ),(156439/25000000:ℚ),(88049/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4984765629483/5000000000000:ℚ),(2789733/100000000:ℚ),(351899/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9981504195851/10000000000000:ℚ),(915949/50000000:ℚ),(19659/25000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996580970419/10000000000000:ℚ),(156439/25000000:ℚ),(78703/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000001669/10000000000000:ℚ),(78711/100000000:ℚ),(78711/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993162727101/10000000000000:ℚ),(625689/100000000:ℚ),(625689/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996580970851/10000000000000:ℚ),(88049/25000000:ℚ),(156439/25000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4972792691983/5000000000000:ℚ),(234223/6250000:ℚ),(39221/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9966119152101/10000000000000:ℚ),(2789439/100000000:ℚ),(625161/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9978090839601/10000000000000:ℚ),(228963/12500000:ℚ),(625161/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981504194029/10000000000000:ℚ),(915949/50000000:ℚ),(351899/100000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4972792691983/5000000000000:ℚ),(234223/6250000:ℚ),(35103/10000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4984765629483/5000000000000:ℚ),(2789733/100000000:ℚ),(19659/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004483/5000000000000:ℚ),(1570983/100000000:ℚ),(352233/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4984765629483/5000000000000:ℚ),(784749/50000000:ℚ),(2789733/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004483/5000000000000:ℚ),(1570983/100000000:ℚ),(1570983/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4984765629483/5000000000000:ℚ),(351899/100000000:ℚ),(2789733/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9939124226941/10000000000000:ℚ),(2787097/100000000:ℚ),(2787097/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(784669097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(784669097/156250000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(784669097/156250000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(784669097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(784669097/156250000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 161 20 1 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3378246367288899504365660633734145373510929587614397481064587887656269085062000771239217865706525337847653494939813845848614439217872481228468345962574035559773284516295184485983527030122673674266904580555611076266424124998146889117180219845169281 (-10836912950582467673049/2785156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379449449002338757995610647660436618201587288323712400872201661417997241322582289078363956315646512389907660499779850588806483533897798650521851218926340664364156958393669529012717495529632174006263851087236617134446198733217112157683924703457538 (-5420386118875925771029/1392578125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372761117962983788206554229082081851873027489620050332291808120344995724813029478057693778210803405141113153062440363433834373873096112555771393645715728508865508044165595882611235205430810348828272126391785605336743288153255769098292839113896193 (-692436294650548640073243/178250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379146002251779863211468357354682854511695610926794659611600811806041722035372871950543234476674359714009336804491685123874853318531970590376094435431551824621402846733810357775996895420112517763569906750480811597996735201685093389930198662242432 (-693747125848406644914819/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3369932551449941884789095982127072579868656973351996398637769837303894833203084312629797809706658794249652093710604802391959493805214817941047638661939459786727043579226742207555594708693806452989785447347780826765772957620450509073707833059991680 (-27674223417992832807/7130000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3378211594635509493171785411416762797096206561127676412873498258618175084297600209214908225260325875493793605864954652331634324958789540007972429110745899941884815531296817808230327294817952870510413260385830598934037326384995672907297907533373569 (-43347205323906053008339/11140625000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379360863388720166926201139808738843298822787403086399468207444320804393990216441491888743467939171099088702688549295606197920436748632699084908179719195126232215663287100751645807968583235357744911657990204145281857474540107649401024904850911493 (-1387582476673385688999027/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379267172576552448464100569489199647366377870000964962789000684246669468767212100706604401690668991013485986337089808393366441240852813328858459830106318160104403960715194182150495632455252762529055862644245494065659419127546258094884394721161477 (-173442998483752740042903/44562500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379315281258808206060309543563042864104574806201703514747277913271665519252182351990308069253118478505524313754709415911055595902949255068568268102619663055151430298021428166786482961081350456770261040189993758515543746575859208411480139520872578 (-1387563770630098004737053/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379254175157794500324695700497538025013815303347755030063266775051982063000375285805421173739703574462404508917525947084577905798175040901711122948324580210567572238949339260575878315836711222040666458902291926502026339867990442050589447518236935 (-1387538692584769781696333/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3379165980248146690511471644631251043780549280339642141598862404206389305171577458089712276787290629779473780792900016213700674656646353699729393469592618798368672791607837818618689313663370298271756676270771276729664759750324430773294959282696450 (-1387502448995730041535443/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3378066721603182798422690230403229344882673888538974254765453074721069202680186465193400739327269530195237223515269000437707592424156164084349394284152232427121647758416678690308636394925009239067194733247508961115501084232033860618308876032987265 (-693525542810554845460743/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372213507277683029911011626101538511654250910363927034607706993770170209377185200223575284409458793701436655922978232676484083005225211638951045669327890192043938654572727432931845312515779629622186841835527251083302679026590871792478180100354305 (-43270241729399160002607/11140625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3377430134600293860895443395369129830318074998301247436539656608040650467845945130875838781129078756168856817840011437636397215775518567003886570398833922596643725901702804177674185376408048323422071260354583054141168223191898215239477566211301505 (-13867896956636726942427/3565000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379290172016959412244614549923496338922769365003133630487210295565905337632603511372095129476748333467627243337423857436047730528852687298588868445274066025470237008047187963902439379648359104311452991993536760602656984414737567171112810359632132 (-1387553429126112367639557/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379249043912312535197925019438078795280527942081421687039570236959703786878259893533773019726733073135703086638137803587406530142214136197415324694705927702560763354043306237947457662087607940833677839914458244855191407897316078617436401212342402 (-138753655652359669123911/35650000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379233259471897403975807886770851877078868138329808197284399656698322170129325669818886284729164276135562074522058186849092031938663038249836780217141711893214743657300993993065836675424627241318865699924712642613150815210758961301339839716471044 (-1387530068934207764289557/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379216094544118976609377680780622633185050364499825218015521123292454498738692397527652780615232585056418733345768450812805669357356062080146028088615247663335051938239808785790423720874079684819555889156370723548499078896070360207672708316344587 (-1387523037457091475018303/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3379216016403324553140710813843975148690114353151757353442896434837288595251819333477860574554191207419682764199940118685051337006578091250649059367196433197257187198915415562458538244188042116656676821813339318769934146998727991570943265023537420 (-1387522987075520688635443/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3378375143317635188300678231981633766982100010676669601771855850233561840391073297971951009270152354187168242699691175116759754143783866461605536020792182449440885327935804368999208931350902794086535934624640870257824654519744303627735348927082764 (-277435544833724314639407/71300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3378550308931155035393624244026500691265391711082068207159477397369996563588262377098637377153792540532365523089766353346423983212632960623270941678261322844170344002820206138312939383850676492614896126936035537738217466888594697541305133297266816 (-86703104216039096947911/22281250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372015680833863833833372756215364194545261707008662116393844486988322128328798022935907330759773107660051030284497917334081173684110650347775128749434277426851077676858736027221749809550850837294747282507895789420247524108515457076834432299380995 (-1384566510236640522512907/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3378143325628366849910208579856251667295837622902542957147432480647016980264578660743520753520412373165539420917422742499257407824745889552940175298212116468989576845004655627385015689962878058856939605928489317534595523006331278729144298928681219 (-693541268112174637094457/178250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3377239601297260750594265540724971796202234265722849071975489790026284515623490560816690634153694173201741794577017517334068618759482247526317045370834252337085333211365403423996347683091209743845696595443350163069472331331759118338515647994867983 (-346677866745140395252319/89125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3366867921597817908121279139561721464864754626834651242842220751836705354599794760501985126884292147650395957193033162441811262036496138502962779188388151634053824671069301730033490590326648047363641386340343457427726368784847851800038961997230351 (-691226390770645186185181/178250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378256369310549199328702281705081891760154386064679794685570203789639988051389393334762874691435291587043725624401590493003300533957955048827881558466736242974581417391568903591119819382429947211792518511710721656764772674089520769878298526613634 (-693564487923459341626893/178250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3377880954888591838105012340278924809461788784340152827484921996726280306870683209159574388179788803099606315854727067350781058122188937633484810913440919706549551492406276034236803088332246177507179653821094920140424124343139182082054388323070082 (-346743708114694614939819/89125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378229280501915259836798805185184677933588982840141938591941271211196025303171449335763530775227125114919658063336987286537721650085819918842416723416833124086101359637656750145602963090423179059857089998195859780289657783878890885486839721767042 (-1387117857485051948398451/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3377132887019403184096728921015622407097304094079393914689521054448193952053157796075777432148943152696532535018267748369703163561244469353559610326828026630821120048479676769400120791925556306442880014166480703299182209425097008843153944574787714 (-693333825511864225714819/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3363729084038196973098814922145617277142952442868883812570800503165430384722666769870835199763117813575622751570080614989588606319798848960248171173148344259885153492442554390504234410515537983030656744464673013214856785981359555379805104953925762 (-345290998996370199652319/89125000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (253/80:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤161) (j : Fin n) :
    Fin 161 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough161 : ∀ j : Fin 33,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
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
    have valid := supportThrough128_packet0 offset
    rwa [atIndex] at valid
  by_cases h161 : j.val<161
  · let offset : Fin 33 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough161 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 161 20 1 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3378246367288899504365660633734145373510929587614397481064587887656269085062000771239217865706525337847653494939813845848614439217872481228468345962574035559773284516295184485983527030122673674266904580555611076266424124998146889117180219845169281 (-10836912950582467673049/2785156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379449449002338757995610647660436618201587288323712400872201661417997241322582289078363956315646512389907660499779850588806483533897798650521851218926340664364156958393669529012717495529632174006263851087236617134446198733217112157683924703457538 (-5420386118875925771029/1392578125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372761117962983788206554229082081851873027489620050332291808120344995724813029478057693778210803405141113153062440363433834373873096112555771393645715728508865508044165595882611235205430810348828272126391785605336743288153255769098292839113896193 (-692436294650548640073243/178250000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 161 20 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3379146002251779863211468357354682854511695610926794659611600811806041722035372871950543234476674359714009336804491685123874853318531970590376094435431551824621402846733810357775996895420112517763569906750480811597996735201685093389930198662242432 (-693747125848406644914819/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3369932551449941884789095982127072579868656973351996398637769837303894833203084312629797809706658794249652093710604802391959493805214817941047638661939459786727043579226742207555594708693806452989785447347780826765772957620450509073707833059991680 (-27674223417992832807/7130000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 161 20 1 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3378211594635509493171785411416762797096206561127676412873498258618175084297600209214908225260325875493793605864954652331634324958789540007972429110745899941884815531296817808230327294817952870510413260385830598934037326384995672907297907533373569 (-43347205323906053008339/11140625000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 161 20 1 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379360863388720166926201139808738843298822787403086399468207444320804393990216441491888743467939171099088702688549295606197920436748632699084908179719195126232215663287100751645807968583235357744911657990204145281857474540107649401024904850911493 (-1387582476673385688999027/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379267172576552448464100569489199647366377870000964962789000684246669468767212100706604401690668991013485986337089808393366441240852813328858459830106318160104403960715194182150495632455252762529055862644245494065659419127546258094884394721161477 (-173442998483752740042903/44562500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379315281258808206060309543563042864104574806201703514747277913271665519252182351990308069253118478505524313754709415911055595902949255068568268102619663055151430298021428166786482961081350456770261040189993758515543746575859208411480139520872578 (-1387563770630098004737053/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379254175157794500324695700497538025013815303347755030063266775051982063000375285805421173739703574462404508917525947084577905798175040901711122948324580210567572238949339260575878315836711222040666458902291926502026339867990442050589447518236935 (-1387538692584769781696333/356500000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3379165980248146690511471644631251043780549280339642141598862404206389305171577458089712276787290629779473780792900016213700674656646353699729393469592618798368672791607837818618689313663370298271756676270771276729664759750324430773294959282696450 (-1387502448995730041535443/356500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 161 20 1 :=
  .split 2 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 161 20 1 :=
  .split 0 false packedTree3_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3378066721603182798422690230403229344882673888538974254765453074721069202680186465193400739327269530195237223515269000437707592424156164084349394284152232427121647758416678690308636394925009239067194733247508961115501084232033860618308876032987265 (-693525542810554845460743/178250000000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 161 20 1 :=
  .split 1 false packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3372213507277683029911011626101538511654250910363927034607706993770170209377185200223575284409458793701436655922978232676484083005225211638951045669327890192043938654572727432931845312515779629622186841835527251083302679026590871792478180100354305 (-43270241729399160002607/11140625000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 161 20 1 :=
  .split 1 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3377430134600293860895443395369129830318074998301247436539656608040650467845945130875838781129078756168856817840011437636397215775518567003886570398833922596643725901702804177674185376408048323422071260354583054141168223191898215239477566211301505 (-13867896956636726942427/3565000000000000000000:ℚ) true)

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 161 20 1 :=
  .split 2 false packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 161 20 1 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379290172016959412244614549923496338922769365003133630487210295565905337632603511372095129476748333467627243337423857436047730528852687298588868445274066025470237008047187963902439379648359104311452991993536760602656984414737567171112810359632132 (-1387553429126112367639557/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379249043912312535197925019438078795280527942081421687039570236959703786878259893533773019726733073135703086638137803587406530142214136197415324694705927702560763354043306237947457662087607940833677839914458244855191407897316078617436401212342402 (-138753655652359669123911/35650000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3379233259471897403975807886770851877078868138329808197284399656698322170129325669818886284729164276135562074522058186849092031938663038249836780217141711893214743657300993993065836675424627241318865699924712642613150815210758961301339839716471044 (-1387530068934207764289557/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379216094544118976609377680780622633185050364499825218015521123292454498738692397527652780615232585056418733345768450812805669357356062080146028088615247663335051938239808785790423720874079684819555889156370723548499078896070360207672708316344587 (-1387523037457091475018303/356500000000000000000000:ℚ) true)))

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3379216016403324553140710813843975148690114353151757353442896434837288595251819333477860574554191207419682764199940118685051337006578091250649059367196433197257187198915415562458538244188042116656676821813339318769934146998727991570943265023537420 (-1387522987075520688635443/356500000000000000000000:ℚ) true)

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 161 20 1 :=
  .split 2 true packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3378375143317635188300678231981633766982100010676669601771855850233561840391073297971951009270152354187168242699691175116759754143783866461605536020792182449440885327935804368999208931350902794086535934624640870257824654519744303627735348927082764 (-277435544833724314639407/71300000000000000000000:ℚ) true)

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 161 20 1 :=
  .split 1 false packedTree16_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3378550308931155035393624244026500691265391711082068207159477397369996563588262377098637377153792540532365523089766353346423983212632960623270941678261322844170344002820206138312939383850676492614896126936035537738217466888594697541305133297266816 (-86703104216039096947911/22281250000000000000000:ℚ) true)

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 161 20 1 :=
  .split 0 false packedTree18_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree19OK_packet1⟩

private def packedTree21_packet1 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3372015680833863833833372756215364194545261707008662116393844486988322128328798022935907330759773107660051030284497917334081173684110650347775128749434277426851077676858736027221749809550850837294747282507895789420247524108515457076834432299380995 (-1384566510236640522512907/356500000000000000000000:ℚ) true)

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 161 20 1 :=
  .split 1 true packedTree20_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree21OK_packet1⟩

private def packedTree23_packet0 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3378143325628366849910208579856251667295837622902542957147432480647016980264578660743520753520412373165539420917422742499257407824745889552940175298212116468989576845004655627385015689962878058856939605928489317534595523006331278729144298928681219 (-693541268112174637094457/178250000000000000000000:ℚ) true)

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree24_packet0 : ClippedChartTree 161 20 1 :=
  .split 2 false packedTree22_packet1 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 161 20 1 :=
  .split 0 false packedTree13_packet1 packedTree24_packet0

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree24OK_packet0⟩

private def packedTree26_packet0 : ClippedChartTree 161 20 1 :=
  .split 1 false packedTree2_packet1 packedTree25_packet0

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree25OK_packet0⟩

private def packedTree27_packet0 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3377239601297260750594265540724971796202234265722849071975489790026284515623490560816690634153694173201741794577017517334068618759482247526317045370834252337085333211365403423996347683091209743845696595443350163069472331331759118338515647994867983 (-346677866745140395252319/89125000000000000000000:ℚ) true)

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree28_packet0 : ClippedChartTree 161 20 1 :=
  .split 2 true packedTree26_packet0 packedTree27_packet0

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet0,packedTree27OK_packet0⟩

private def packedTree29_packet0 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3366867921597817908121279139561721464864754626834651242842220751836705354599794760501985126884292147650395957193033162441811262036496138502962779188388151634053824671069301730033490590326648047363641386340343457427726368784847851800038961997230351 (-691226390770645186185181/178250000000000000000000:ℚ) true)

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30_packet0 : ClippedChartTree 161 20 1 :=
  .split 1 true packedTree28_packet0 packedTree29_packet0

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet0,packedTree29OK_packet0⟩

private def packedTree31_packet0 : ClippedChartTree 161 20 1 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378256369310549199328702281705081891760154386064679794685570203789639988051389393334762874691435291587043725624401590493003300533957955048827881558466736242974581417391568903591119819382429947211792518511710721656764772674089520769878298526613634 (-693564487923459341626893/178250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3377880954888591838105012340278924809461788784340152827484921996726280306870683209159574388179788803099606315854727067350781058122188937633484810913440919706549551492406276034236803088332246177507179653821094920140424124343139182082054388323070082 (-346743708114694614939819/89125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378229280501915259836798805185184677933588982840141938591941271211196025303171449335763530775227125114919658063336987286537721650085819918842416723416833124086101359637656750145602963090423179059857089998195859780289657783878890885486839721767042 (-1387117857485051948398451/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3377132887019403184096728921015622407097304094079393914689521054448193952053157796075777432148943152696532535018267748369703163561244469353559610326828026630821120048479676769400120791925556306442880014166480703299182209425097008843153944574787714 (-693333825511864225714819/178250000000000000000000:ℚ) true))

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree32_packet0 : ClippedChartTree 161 20 1 :=
  .leaf (decodeClippedLeaf 16 3363729084038196973098814922145617277142952442868883812570800503165430384722666769870835199763117813575622751570080614989588606319798848960248171173148344259885153492442554390504234410515537983030656744464673013214856785981359555379805104953925762 (-345290998996370199652319/89125000000000000000000:ℚ) true)

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree33_packet0 : ClippedChartTree 161 20 1 :=
  .split 1 true packedTree31_packet0 packedTree32_packet0

private theorem packedTree33OK_packet0 : packedTree33_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK_packet0,packedTree32OK_packet0⟩

private def packedTree34_packet0 : ClippedChartTree 161 20 1 :=
  .split 0 true packedTree30_packet0 packedTree33_packet0

private theorem packedTree34OK_packet0 : packedTree34_packet0.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet0,packedTree33OK_packet0⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree34_packet0 from rfl]
  exact packedTree34OK_packet0

private theorem numeric310Signed330BoxG13S5Grouped4Support16 (p : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(253/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (253/80:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG13S5Grouped4Support16 (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9222434667/3921500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((81904297/71300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12450515990653/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)=(12450515990653/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(1415364768719/1000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)+(((1703131696537/10000000000000:ℚ):ℚ):ℝ)=(1415364768719/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (253/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12450515990653/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(253/80:ℚ)) ⟨12450515990653, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1415364768719/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(253/80:ℚ)) ⟨1415364768719, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG13S5Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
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

private def gridExponents310SharedP51D16N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228489423879, 10228489423882), (10458591519709, 10458591519712), (10690292976015, 10690292976018),
  (10923580788939, 10923580788942), (11158442250702, 11158442250705), (11394864938647, 11394864938650), (11632836704849, 11632836704852),
  (11872345666245, 11872345666248), (12113380195244, 12113380195247), (12355928910800, 12355928910803), (12599980669918, 12599980669921),
  (12845524559547, 12845524559550), (13092549888872, 13092549888875), (13341046181945, 13341046181948), (13591003170664, 13591003170667),
  (13842410788060, 13842410788063), (14095259161883, 14095259161886), (14349538608475, 14349538608478), (14605239626902, 14605239626905),
  (14862352893343, 14862352893346), (15120869255708, 15120869255711), (15380779728490, 15380779728493), (15642075487826, 15642075487829),
  (15904747866757, 15904747866760), (16168788350684, 16168788350687), (16434188573003, 16434188573006), (16700940310911, 16700940310914),
  (16969035481378, 16969035481381), (17238466137277, 17238466137280), (17509224463652, 17509224463655), (17781302774138, 17781302774141),
  (18054693507512, 18054693507515), (18329389224364, 18329389224367), (18605382603902, 18605382603905), (18882666440863, 18882666440866),
  (19161233642542, 19161233642545), (19441077225917, 19441077225920), (19722190314887, 19722190314890), (20004566137600, 20004566137603),
  (20288198023867, 20288198023870), (20573079402679, 20573079402682), (20859203799794, 20859203799797), (21146564835414, 21146564835417),
  (21435156221932, 21435156221935), (21724971761759, 21724971761762), (22016005345219, 22016005345222), (22308250948514, 22308250948517),
  (22601702631748, 22601702631751), (22896354537023, 22896354537026), (23192200886587, 23192200886590), (23489235981043, 23489235981046),
  (23787454197615, 23787454197618), (24086849988461, 24086849988464), (24387417879045, 24387417879048), (24689152466552, 24689152466555),
  (24992048418352, 24992048418355), (25296100470513, 25296100470516), (25601303426351, 25601303426354), (25907652155025, 25907652155028),
  (26215141590178, 26215141590181), (26523766728608, 26523766728611), (26833522628982, 26833522628985), (27144404410585, 27144404410588),
  (27456407252105, 27456407252108)
]

private def supportGrid310SharedP51D16N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP51D16N64[i.val]!⟩

private theorem supportGridValid310SharedP51D16N64 : supportGrid310SharedP51D16N64.Valid (51/35:ℚ) (51/35:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[919035219683014557913628035687356115814247289182754870012690059600145122194256667210747750316565554854441526930302085445598553253837836740399191145281922285754084002636413696668347675160106590895330407246693943136239930424151780965016521744516550323092006888551648144315253441439262725483487850055128263151743721911951941179153514389847988504083716412320387694787856147980455053420999750811205498589269458310451250,
  848335399592695900616645658743394108197067605333737046803529996638757104831187268365158342782979431958730338707133045894403119018232659291764304556556643585091264089337225315290125322096791585765127586059996358926537468473341323873391522959281420280443108724567188693289041822111112076286720415216871751670376042224566845417051227199567996618560832750755149108157404162174083634603148286407925738697389302915280029,
  392561785773902402263492927137337671466055057364261245972350078618107308514839831156114716702080802529622107525556162459261204129508945435467156301506064081880572377165204921071922408724079027487022472058361443792126614074521079897234642125311752307567157130484857800920625986235198633434661467410872486066027819607071503910004601110849286192570809714568987782096724054627880933679761995817764357136872768077570912,
  924367756567745927696444258402368729860582860682908201883527368230218772677819001428192911669495337023247330162068444276622448871696138283204731079984299076987386985710778899456583064974506517479265852996220780639421100804658913369943134396471790459306714938368204826018304826346941999643358065218050430576775264816414087222645271610670448322715503408140084529617784260296122941931999857797922764439076967233535643,
  972822510992531158789939154530665681510895903803156449485004860904440083123261114133862658117310726787669049054375393434991513332997396732811923104192258940947161458653246123777768709054038670510674089732649969928770817550539480139137571050837119553392230805477969129918493829732492270075441699135454250967093532562071058031668461259577942294018099063861108671468733950251317690999464865219750501648433741658472761,
  927326295893227883313323153371276931298653339467749667196458912380125133163622080611924420002122465960357770161932084434821992550963226112413975387388079778988200397597345456332122653523405278208368237060152051762074543146931528810738247387400956064398706495726878260737016053019415186461094735056856630641613147302758928289135191367277065339830665306702770965198089404448885025891316265855953512232080236038559899,
  395820564459336901472004532725783808176724263207649687700255563890101842231050019666490416396248483879044173995338230589883859112300864802737368676589099339752054395970856359430812892653133444949602830141215182975693505297170261786575504563466601908399839208508622355547016114974301254997594996486989736145425746905483385065411304780650706319376528140761802419868809800192985408857982411900473178838656244357992585,
  846419400804362030045976122885898053152334586068545508369856552919303832331551110220042829949970676632705142403909523076007695022742071598200422675744409955863066269373295777978008818429668030565537537265686797293396443688615880445172467655803557281024169937542477154567122631511325391395221040608464728541709252957279195933894692385743646457571182307070503048959345915593066896610261921097921690116723527917254650,
  973482031218976594551326700657704568702764654638427836881552993260897463755515624210794614505713493643178334465826445920034493363220406730208030346497575264488617389180194579479137525210477259036373864134962647283087076002652007506643624670586227478780441588242437483177349555155083562969052015158160311603033106754358101107511100199900659041692184957663251622344830278408087859695830661232892936726433719462114862,
  929823733824397248349815915718067275140335211387486099095398602353455411092818217321271080983759794073529245362471810585113308977799292079387691633121128728799941858328924186404314672084049756043925832643358303575923195278246716572121991961048605276342008784835930370373534725888914954132231560062888916827905183257841423174132977567606389272175329648575049401697513391075690362283329658363711236059350607225777512,
  421263989162268289889356817693348375146176152469513676668676277113897819611049175422905304076765842614620112401154326479690344595038441115055549954725600799233170338576383294486296504997446147156179683842057715169989606111470894490716611007414004519978255476471344036453266938578187451539563474489146274067440532155279264196986826301833036202663213001623666388175303211676597685470370610259027548902937824621835589,
  998528532284010075939719009993805459294857069761196665139013058328822037133574656391396990984142567795410290446052350957354585119440276160196284034749897596833592179791904393186993665711328525184098981243651834435708003973451240460529922045870911213366742520842254716015672526301376428183008180677907711482247071043016588729195807177903284683651179712149717451355566528022266126891585762203861027045666822485770644,
  118040543617743443462402185687148226197809437171597685788429635063270548405990802939520339606920138112568532974944613375232738391329554636030797421653646219]

private def model_packet2 : ClippedChartReplay 64 198 24 1 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP51D16N64 (by decide) (51/35:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(75731/100000000:ℚ),(341849/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(341849/100000000:ℚ),(341849/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996673535279/10000000000000:ℚ),(303983/50000000:ℚ),(341813/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(341849/100000000:ℚ),(75731/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996673535279/10000000000000:ℚ),(341813/100000000:ℚ),(303983/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(2734183/100000000:ℚ),(341531/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1247736563363/1250000000000:ℚ),(111903/6250000:ℚ),(75661/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1220297062/1220703125:ℚ),(303983/50000000:ℚ),(75723/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9986669069961/10000000000000:ℚ),(1408323/100000000:ℚ),(3351/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(75731/100000000:ℚ),(75731/100000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(2493681915877/2500000000000:ℚ),(2172573/100000000:ℚ),(16739/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4990762306763/5000000000000:ℚ),(1790427/100000000:ℚ),(67283/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993347787173/10000000000000:ℚ),(18997/3125000:ℚ),(18997/3125000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9946502425351/10000000000000:ℚ),(3677919/100000000:ℚ),(75477/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9966775922779/10000000000000:ℚ),(170869/6250000:ℚ),(303701/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9978571423309/10000000000000:ℚ),(223783/12500000:ℚ),(303701/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990946255129/5000000000000:ℚ),(111903/6250000:ℚ),(341531/100000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9946502429587/10000000000000:ℚ),(3677919/100000000:ℚ),(170351/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(2734183/100000000:ℚ),(75661/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000351/10000000000000:ℚ),(48063/3125000:ℚ),(341849/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(384149/25000000:ℚ),(2734183/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000351/10000000000000:ℚ),(48063/3125000:ℚ),(48063/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(341531/100000000:ℚ),(2734183/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1242531340591/1250000000000:ℚ),(2731661/100000000:ℚ),(2731661/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(27566306627/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(27566306627/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(27566306627/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(27566306627/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(6655931/400000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(-401/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 198 24 1 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3399305597824610988237710837453239358483764369886416471786015265783912821851717444213663957459910596075987787516905526518234463420200800438983239143135747550076047393766453137875735075548321724124580562048844918189485639622819542941737962507784321 (-770708812710776964303269/196850000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3400828431667651761522590980633066855289542461704105297577367429400655680614747264716164203012648046016644760250379947742712149592611643415469753413716319597357297664424135484563326145797888904176340627215322447444855905567950012305388763855016194 (-1542108160750186453482051/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399090319936768128040097742437207328751276148478280450241840841825945654653454197618466507949683301248113571049885066651696197570521443900419034589896639431340396107074574625024318683100443184864349286983382638910470461133999897747929765618733314 (-1541320016625822106762051/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3388355702295498469896903659516865689620569993505978222420958342682083673826604203094944475133878369885572257549100504026176543164389853880621676722221967867187312045808874553258114175981891441208294830669363816220934200710965242694175954267885825 (-30729048116742870054783/7874000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400691242480081071385157612770233497427909417485695366516167489457510702247804975428692113596444565407181121069428828593919322494150683254710740298494409021850332198651935983989115451666685959209295895362824513308800496962162902638325534527651968 (-30840919342143270193383/7874000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387599038938955210705000952710285261442440399927161632389713543260379866540242643997889907922095568617784132035936755730455716866357603981051225565937240032069676796289089933337268683424224776307113797792586768485098602404535020569244214702723200 (-1536109287995945596337419/393700000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3399326513510508395374247656558660141147980524360338960476302046118652412122075006949441046754196482935176311212814130540990064543953179199388818644027038260989167863377664438954705833515822230367256278298725225230635706005081794694071113362784385 (-154142711352493618911/39370000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400865522497934543682559807574275152141889368925116251823998579881027856290794485086058578577980796453825690119392103266323536674824611951845365343554844477505711248592120023012435767913628752212148474127498539261958010899840861973341115960086791 (-96382811278596373249011/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400479871631945289178911054041981005581870435308794690234454354350337873462086556505383584828142886958413573308070315106693737540065312346840430724169625228220925627781467371856533055318223543772957561436863855368636206700694448233320918665285763 (-1541950089042778186090617/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396932930751486925698932689013878159773124066579272127780338419894443089196595667920495855520791487153323617374925221288950196507542047082743378128618149526795300077649405721616877092960435475035047886968379531881698649211083597768631474962649351 (-154034174916161191435067/39370000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400762064086499444616443050132380736484958177763943867032766494559047429496946915640291112554979314780669096716819338292948362113887573170859822115101805491012229288598847359078144082168921251817698086005310591588392067842128022630576446826434823 (-1542078075768256632642491/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400547854122842837190739224082281906854745419885229963876424715865182423411811867005915471788338061476831535064395206115798745779960878580957585005312732903525221409575543111013971983069038419949858843885017352066377620122599214672180348770144519 (-385495228781015885355999/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396918630986159763831414730871733973164884234485336753510922314591877781311089185751943497339734630442579539174118405680644223024151951161406766552828749591804869251572115795164068562540566963921642638372302422982357437330364618745763219829772551 (-770167621708403211748247/196850000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400812985837344001391732130836549596042778141150870596222093378353100091512907547934093443192777277453574996077097155224537194067572665561165775158754944911449546844069069943233655198955893467281637168227193607775251892823807321224353625703501954 (-771050569704912953819477/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400500084050695168546535038272690777836570178524827934509269760616003882738431688419323005117707002343825142609297828899637226538146404932949367738630827527430109054845081919208023048091257390636900062620150028024539036131246947547127599008928012 (-1541959286348976292810617/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396873257231698723732658463785726810701792305146328562062897985101921817289982028911911405442072244141853454442315359721411479606065151411623750381210061760602350226223831144893992892990352721410574334043611594151221560199759929564724238779621506 (-1540314696859162356801731/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400875029627887326032566302733610632904134757299812753254121812268303241096099405985786708132836589276868568729993971683368002058815674122383046701682671688176614281257257790630461224523289743185384404905742773152284741234628942850450623973380364 (-1542129274289463051813111/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400825488364405769564341042184293371225342440037899897510173576278642959204225505475107424449389653308623345083115251535943214499043443513507584087545384142402001317701459948142827122266516068541078270752260303112926495348817184815303691181052162 (-771053412613362397422949/196850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3399318048257810050712222486521074776283833594063682530496946106868827287795187943410224087577973861834961858814654547393422470226262929290691095226433317593367100194032303508076203566795872560261113386331446369792837870774135167870950792872292481 (-192677907281815965030711/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3393464912073104567153172856802334857548772747283136993542353195739870605611039365981399282762497514101883500937259329536082849060877737411445525584662135638354129033292875457758860862773374529801147375750355212122803234408295373415190949893067009 (-1538769149169513497593911/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3398604180009521102875989359441522914838886610520760140663590150937489713969901839672995211918825688257344636571388113317665603157667813124899954050627423744734410680299372747629024653113970859644586609073773636277549756346532524810510069663379585 (-192637444708911208714461/49212500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400798972588262604695570187374980187227205692672903031039212553621608281660750597131757691109939194587056027153869522456577210032984272928002934161160982804581378755042471522104398203624309608242080664401856705592949925663649274445550733616545920 (-48190463173842865673127/12303125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400537331162566131853690814717712355010456402517044273739572426419134300491037159276300252663723485057302536546601291002691310773615697701339375946073685363092640820257078150904725339368198022854430580836419553333063457482987257605349692479721734 (-308395235762127578394511/78740000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397039879451726668042851679466365364675019576590864540187241071874291656159933879802608759409234819731730276958037515444628563519653371608645850123344709458716702345873016606092746923091017973081236927643659469753145682239456489486912999293276422 (-7701951185657102823/1968500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400868856505150774563304448449886389632014356032456129754736390833577059784536758461519686082723241467199225155263104563687883592838086282626582016860483151759212728012788849950837965312031505033591143688537226446593573302118509417187370708062470 (-192765808756956278631669/49212500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400875029627887304280843667330088413265275992547396085925043838498554386576765932749360311476820555282435699093599097904902068151400095762867435625350257618358349299938750393927576261599641925410798430206388457587818086759095480871180153500795010 (-192766159010575480157603/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400855312100834231698990985832748169424395429663910897081503373983756100931843211111724563636320489525063534021531593880296607539396992342753876893450645018715736983337144445559801386311130297269488490211167976579489060066975962199098036117393679 (-192765045141443788821353/49212500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400847784537665925385963531763783124989801887950771098667988333566340357794907981599142471978929500378836749116297612533706394342897299185192824198064035151811192188385702840014068867087891051312859661454177289078726047718053192606691977673134352 (-1542116932154162441184547/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399607325477699439943337323557845519705538940790532184857840304206686614031679487429704497079044877351755186768733731595841618901431448891884031268508593224592170826809612245910497097830956704405033083269052602672495406714042391565041662748610832 (-1541554455923982014667419/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399599771867599458161762484236300205981552772668931209816723441376552170820061360755916649120975166676748727605376731122855991586783192239789064052170416618733779032233483739464237832102818849946048973052381069135556168564878146219100318737014912 (-1541551038745305272130591/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3393474419203057748557527577630246458471423136300930680000763924514726844156776499747028745620760784729525189686549241501610330001196843911483784965688513861841769245792043024807078619064894755024061879161382445888651203192616978904199069308637445 (-1538773464550069220575239/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399814059972049741445104979276711154926245098489716642333171946830225934455298364177792985102986561287037316560010742762781161036880751857536149245244584607678011646248860505085413077804392446917801928836786002727911076466121966854496707402092805 (-1541648182340876032642257/393700000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3398593266345273934326091097399984055758857490011948885265609245160899731441072545770380291586391077160363721377133272359127680665918817256926502590202346842897530969120386439341575482027600840157883323297165853137200257455628413011896203462922515 (-154109461684963480671/39370000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3387015379300626826469257262721016447042036794706027928719401024540737356105322275540924629630188031287347260587590838862692408584139133934599575991533735603043224493003414728864141049636859072404476621091086403254923899595754055165379925974274323 (-30716892577229456133/7874000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399104098763467433140869230530653409840085108697966621237317265321780302268899600728445472173770520245115668164224067957949184817753301918126437737770750539887693449290100839209825041859022877472715175969993892817269345281365578567532785455685762 (-1541326263874981375832419/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3399539759737703247291755253133713064661170833366252378536184032646750686634481841492840131864453958643004460276135315026388436354982759975435232059120491985339134979849633813386011200208190143167112750106668755970606110936181702994069437213159554 (-77076191690101878543/19685000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399903218618158129729103526375601594656680409502946389447660700011378047770544029454915151217109694063201919006083369921280069323266572238070268320187325556026078554203690976585524231969739204753377636701756886300986285579739451345210091026956418 (-1541688635142346188213251/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3382537468998840046603183893345465190563419036418344956206799313437535428545547183928118288518812803223170332555303936671142181222304763084105297987779362567651198564812907081534344647775361571615617462138176264216266037035757964597410590503276674 (-1533814157637573881707257/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396866537123403197473965788580871064149517228889448472328719989665476098125259216639658336137335605455101193577887857534508605684117951591798065840425652527279193243294344038335508921172403388149568682172416921166233333277355004912484951509545090 (-308062329801305335197/78740000000000000000:ℚ) true)))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤198) (j : Fin n) :
    Fin 198 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough198 : ∀ j : Fin 6,((model_packet2.core.support (supportIndex_packet2 192 (by decide) j)).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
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
    have valid := supportThrough128_packet1 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet2 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h198 : j.val<198
  · let offset : Fin 6 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet2 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough198 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 198 24 1 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3399305597824610988237710837453239358483764369886416471786015265783912821851717444213663957459910596075987787516905526518234463420200800438983239143135747550076047393766453137875735075548321724124580562048844918189485639622819542941737962507784321 (-770708812710776964303269/196850000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3400828431667651761522590980633066855289542461704105297577367429400655680614747264716164203012648046016644760250379947742712149592611643415469753413716319597357297664424135484563326145797888904176340627215322447444855905567950012305388763855016194 (-1542108160750186453482051/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399090319936768128040097742437207328751276148478280450241840841825945654653454197618466507949683301248113571049885066651696197570521443900419034589896639431340396107074574625024318683100443184864349286983382638910470461133999897747929765618733314 (-1541320016625822106762051/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3388355702295498469896903659516865689620569993505978222420958342682083673826604203094944475133878369885572257549100504026176543164389853880621676722221967867187312045808874553258114175981891441208294830669363816220934200710965242694175954267885825 (-30729048116742870054783/7874000000000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 198 24 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3400691242480081071385157612770233497427909417485695366516167489457510702247804975428692113596444565407181121069428828593919322494150683254710740298494409021850332198651935983989115451666685959209295895362824513308800496962162902638325534527651968 (-30840919342143270193383/7874000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387599038938955210705000952710285261442440399927161632389713543260379866540242643997889907922095568617784132035936755730455716866357603981051225565937240032069676796289089933337268683424224776307113797792586768485098602404535020569244214702723200 (-1536109287995945596337419/393700000000000000000000:ℚ) true))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 198 24 1 :=
  .split 0 false packedTree0_packet2 packedTree1_packet2

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree1OK_packet2⟩

private def packedTree3_packet2 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3399326513510508395374247656558660141147980524360338960476302046118652412122075006949441046754196482935176311212814130540990064543953179199388818644027038260989167863377664438954705833515822230367256278298725225230635706005081794694071113362784385 (-154142711352493618911/39370000000000000000:ℚ) true)

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 198 24 1 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400865522497934543682559807574275152141889368925116251823998579881027856290794485086058578577980796453825690119392103266323536674824611951845365343554844477505711248592120023012435767913628752212148474127498539261958010899840861973341115960086791 (-96382811278596373249011/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400479871631945289178911054041981005581870435308794690234454354350337873462086556505383584828142886958413573308070315106693737540065312346840430724169625228220925627781467371856533055318223543772957561436863855368636206700694448233320918665285763 (-1541950089042778186090617/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396932930751486925698932689013878159773124066579272127780338419894443089196595667920495855520791487153323617374925221288950196507542047082743378128618149526795300077649405721616877092960435475035047886968379531881698649211083597768631474962649351 (-154034174916161191435067/39370000000000000000000:ℚ) true))

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree5_packet2 : ClippedChartTree 198 24 1 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400762064086499444616443050132380736484958177763943867032766494559047429496946915640291112554979314780669096716819338292948362113887573170859822115101805491012229288598847359078144082168921251817698086005310591588392067842128022630576446826434823 (-1542078075768256632642491/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400547854122842837190739224082281906854745419885229963876424715865182423411811867005915471788338061476831535064395206115798745779960878580957585005312732903525221409575543111013971983069038419949858843885017352066377620122599214672180348770144519 (-385495228781015885355999/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396918630986159763831414730871733973164884234485336753510922314591877781311089185751943497339734630442579539174118405680644223024151951161406766552828749591804869251572115795164068562540566963921642638372302422982357437330364618745763219829772551 (-770167621708403211748247/196850000000000000000000:ℚ) true))

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 198 24 1 :=
  .split 2 false packedTree4_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 198 24 1 :=
  .split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400812985837344001391732130836549596042778141150870596222093378353100091512907547934093443192777277453574996077097155224537194067572665561165775158754944911449546844069069943233655198955893467281637168227193607775251892823807321224353625703501954 (-771050569704912953819477/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400500084050695168546535038272690777836570178524827934509269760616003882738431688419323005117707002343825142609297828899637226538146404932949367738630827527430109054845081919208023048091257390636900062620150028024539036131246947547127599008928012 (-1541959286348976292810617/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396873257231698723732658463785726810701792305146328562062897985101921817289982028911911405442072244141853454442315359721411479606065151411623750381210061760602350226223831144893992892990352721410574334043611594151221560199759929564724238779621506 (-1540314696859162356801731/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400875029627887326032566302733610632904134757299812753254121812268303241096099405985786708132836589276868568729993971683368002058815674122383046701682671688176614281257257790630461224523289743185384404905742773152284741234628942850450623973380364 (-1542129274289463051813111/393700000000000000000000:ℚ) true))

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 198 24 1 :=
  .split 0 true packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3400825488364405769564341042184293371225342440037899897510173576278642959204225505475107424449389653308623345083115251535943214499043443513507584087545384142402001317701459948142827122266516068541078270752260303112926495348817184815303691181052162 (-771053412613362397422949/196850000000000000000000:ℚ) true)

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10_packet2 : ClippedChartTree 198 24 1 :=
  .split 2 true packedTree8_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet2 : ClippedChartTree 198 24 1 :=
  .split 0 false packedTree3_packet2 packedTree10_packet2

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet2,packedTree10OK_packet2⟩

private def packedTree12_packet2 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3399318048257810050712222486521074776283833594063682530496946106868827287795187943410224087577973861834961858814654547393422470226262929290691095226433317593367100194032303508076203566795872560261113386331446369792837870774135167870950792872292481 (-192677907281815965030711/49212500000000000000000:ℚ) true)

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree13_packet2 : ClippedChartTree 198 24 1 :=
  .split 1 false packedTree11_packet2 packedTree12_packet2

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet2,packedTree12OK_packet2⟩

private def packedTree14_packet2 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3393464912073104567153172856802334857548772747283136993542353195739870605611039365981399282762497514101883500937259329536082849060877737411445525584662135638354129033292875457758860862773374529801147375750355212122803234408295373415190949893067009 (-1538769149169513497593911/393700000000000000000000:ℚ) true)

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree15_packet2 : ClippedChartTree 198 24 1 :=
  .split 1 true packedTree13_packet2 packedTree14_packet2

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet2,packedTree14OK_packet2⟩

private def packedTree16_packet2 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3398604180009521102875989359441522914838886610520760140663590150937489713969901839672995211918825688257344636571388113317665603157667813124899954050627423744734410680299372747629024653113970859644586609073773636277549756346532524810510069663379585 (-192637444708911208714461/49212500000000000000000:ℚ) true)

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree17_packet2 : ClippedChartTree 198 24 1 :=
  .split 2 false packedTree15_packet2 packedTree16_packet2

private theorem packedTree17OK_packet2 : packedTree17_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet2,packedTree16OK_packet2⟩

private def packedTree18_packet2 : ClippedChartTree 198 24 1 :=
  .split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400798972588262604695570187374980187227205692672903031039212553621608281660750597131757691109939194587056027153869522456577210032984272928002934161160982804581378755042471522104398203624309608242080664401856705592949925663649274445550733616545920 (-48190463173842865673127/12303125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400537331162566131853690814717712355010456402517044273739572426419134300491037159276300252663723485057302536546601291002691310773615697701339375946073685363092640820257078150904725339368198022854430580836419553333063457482987257605349692479721734 (-308395235762127578394511/78740000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397039879451726668042851679466365364675019576590864540187241071874291656159933879802608759409234819731730276958037515444628563519653371608645850123344709458716702345873016606092746923091017973081236927643659469753145682239456489486912999293276422 (-7701951185657102823/1968500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400868856505150774563304448449886389632014356032456129754736390833577059784536758461519686082723241467199225155263104563687883592838086282626582016860483151759212728012788849950837965312031505033591143688537226446593573302118509417187370708062470 (-192765808756956278631669/49212500000000000000000:ℚ) true))

private theorem packedTree18OK_packet2 : packedTree18_packet2.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree19_packet2 : ClippedChartTree 198 24 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3400875029627887304280843667330088413265275992547396085925043838498554386576765932749360311476820555282435699093599097904902068151400095762867435625350257618358349299938750393927576261599641925410798430206388457587818086759095480871180153500795010 (-192766159010575480157603/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400855312100834231698990985832748169424395429663910897081503373983756100931843211111724563636320489525063534021531593880296607539396992342753876893450645018715736983337144445559801386311130297269488490211167976579489060066975962199098036117393679 (-192765045141443788821353/49212500000000000000000:ℚ) true))

private theorem packedTree19OK_packet2 : packedTree19_packet2.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20_packet2 : ClippedChartTree 198 24 1 :=
  .split 0 true packedTree18_packet2 packedTree19_packet2

private theorem packedTree20OK_packet2 : packedTree20_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet2,packedTree19OK_packet2⟩

private def packedTree21_packet2 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3400847784537665925385963531763783124989801887950771098667988333566340357794907981599142471978929500378836749116297612533706394342897299185192824198064035151811192188385702840014068867087891051312859661454177289078726047718053192606691977673134352 (-1542116932154162441184547/393700000000000000000000:ℚ) true)

private theorem packedTree21OK_packet2 : packedTree21_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22_packet2 : ClippedChartTree 198 24 1 :=
  .split 2 true packedTree20_packet2 packedTree21_packet2

private theorem packedTree22OK_packet2 : packedTree22_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet2,packedTree21OK_packet2⟩

private def packedTree23_packet1 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3399607325477699439943337323557845519705538940790532184857840304206686614031679487429704497079044877351755186768733731595841618901431448891884031268508593224592170826809612245910497097830956704405033083269052602672495406714042391565041662748610832 (-1541554455923982014667419/393700000000000000000000:ℚ) true)

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree24_packet1 : ClippedChartTree 198 24 1 :=
  .split 1 false packedTree22_packet2 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet2,packedTree23OK_packet1⟩

private def packedTree25_packet1 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3399599771867599458161762484236300205981552772668931209816723441376552170820061360755916649120975166676748727605376731122855991586783192239789064052170416618733779032233483739464237832102818849946048973052381069135556168564878146219100318737014912 (-1541551038745305272130591/393700000000000000000000:ℚ) true)

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree26_packet1 : ClippedChartTree 198 24 1 :=
  .split 0 false packedTree24_packet1 packedTree25_packet1

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet1,packedTree25OK_packet1⟩

private def packedTree27_packet1 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3393474419203057748557527577630246458471423136300930680000763924514726844156776499747028745620760784729525189686549241501610330001196843911483784965688513861841769245792043024807078619064894755024061879161382445888651203192616978904199069308637445 (-1538773464550069220575239/393700000000000000000000:ℚ) true)

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree28_packet1 : ClippedChartTree 198 24 1 :=
  .split 1 true packedTree26_packet1 packedTree27_packet1

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree27OK_packet1⟩

private def packedTree29_packet1 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3399814059972049741445104979276711154926245098489716642333171946830225934455298364177792985102986561287037316560010742762781161036880751857536149245244584607678011646248860505085413077804392446917801928836786002727911076466121966854496707402092805 (-1541648182340876032642257/393700000000000000000000:ℚ) true)

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree30_packet1 : ClippedChartTree 198 24 1 :=
  .split 2 false packedTree28_packet1 packedTree29_packet1

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet1,packedTree29OK_packet1⟩

private def packedTree31_packet1 : ClippedChartTree 198 24 1 :=
  .split 0 false packedTree17_packet2 packedTree30_packet1

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet2,packedTree30OK_packet1⟩

private def packedTree32_packet1 : ClippedChartTree 198 24 1 :=
  .split 1 false packedTree2_packet2 packedTree31_packet1

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree31OK_packet1⟩

private def packedTree33_packet1 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3398593266345273934326091097399984055758857490011948885265609245160899731441072545770380291586391077160363721377133272359127680665918817256926502590202346842897530969120386439341575482027600840157883323297165853137200257455628413011896203462922515 (-154109461684963480671/39370000000000000000:ℚ) true)

private theorem packedTree33OK_packet1 : packedTree33_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34_packet1 : ClippedChartTree 198 24 1 :=
  .split 2 true packedTree32_packet1 packedTree33_packet1

private theorem packedTree34OK_packet1 : packedTree34_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet1,packedTree33OK_packet1⟩

private def packedTree35 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3387015379300626826469257262721016447042036794706027928719401024540737356105322275540924629630188031287347260587590838862692408584139133934599575991533735603043224493003414728864141049636859072404476621091086403254923899595754055165379925974274323 (-30716892577229456133/7874000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 198 24 1 :=
  .split 1 true packedTree34_packet1 packedTree35

private theorem packedTree36OK : packedTree36.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet1,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 198 24 1 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399104098763467433140869230530653409840085108697966621237317265321780302268899600728445472173770520245115668164224067957949184817753301918126437737770750539887693449290100839209825041859022877472715175969993892817269345281365578567532785455685762 (-1541326263874981375832419/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3399539759737703247291755253133713064661170833366252378536184032646750686634481841492840131864453958643004460276135315026388436354982759975435232059120491985339134979849633813386011200208190143167112750106668755970606110936181702994069437213159554 (-77076191690101878543/19685000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399903218618158129729103526375601594656680409502946389447660700011378047770544029454915151217109694063201919006083369921280069323266572238070268320187325556026078554203690976585524231969739204753377636701756886300986285579739451345210091026956418 (-1541688635142346188213251/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3382537468998840046603183893345465190563419036418344956206799313437535428545547183928118288518812803223170332555303936671142181222304763084105297987779362567651198564812907081534344647775361571615617462138176264216266037035757964597410590503276674 (-1533814157637573881707257/393700000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 198 24 1 :=
  .leaf (decodeClippedLeaf 16 3396866537123403197473965788580871064149517228889448472328719989665476098125259216639658336137335605455101193577887857534508605684117951591798065840425652527279193243294344038335508921172403388149568682172416921166233333277355004912484951509545090 (-308062329801305335197/78740000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 198 24 1 :=
  .split 2 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 198 24 1 :=
  .split 0 true packedTree36 packedTree39

private theorem packedTree40OK : packedTree40.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree39OK⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree40 from rfl]
  exact packedTree40OK

private theorem numeric310Signed330BoxG13S6Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (127/40:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG13S6Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG13S6Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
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
  (∀ (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3522239/3100000:ℚ):ℝ) ((36981639/15500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((81904297/71300000:ℚ):ℝ) ((9222434667/3921500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 0+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG13S2Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG13S5Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG13S6Grouped4Support16⟩

#print axioms solution
