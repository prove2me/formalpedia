-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Off01MinS11_Box330Off01MinS12_Box330Off01MinS13_Box330Off01MinS14_Box330Off01MinS15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T19:28:49.904152+00:00
-- url     : https://prove2.me/submissions/7b962181-555a-4516-ab12-6773a2368b21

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

private def supportWords_packet0 : Array ℕ := #[982616049593052679615632330763283200230138445104574201671074700185493228392351821222454358946368681967126710015169971837215251434242582249018096583309773349571518226575806063969184401960043799973840101274650024003910552688309863067302799839492933130809715002646166451270799703237006538491167684301687627116143914271533524143664022599988011030246869617684247467742808245567830454413704449785472609052720906252049020,
  868810483177785134328810977869283928063109445402791421532863861318009003975833281490655628729580865906694388687532055230205590973269539107193690377809823370793861193730973998298771786209430767565855811902291603943905480171990149149081452892057275722013057281108590014307804535857690619800229178102738693953175324519122693119929891583938081393058805339934758418681075958997897924335271969352094426427145737817201467,
  393332041223186761142691979709525645876882860214472654267050973589524966302725865750557438303170685722388271741853868466353528009016111373986401110365728338192585511606343216396751884183976966938650100742993397919519967909011226057336668354356367938321591015600276114515900076925926763458926835085364011820599685449600290502938303958300980157546246612683150039955296637795325748410432540996987963140418071089487217,
  983282254244393051523116684552409153810274960980338893923778926824834784449081636527561429779659670008630037156711390433519033925772432290350312583617770865505925146601276726931260649018281828514759496208280815310333113400940405797011034398499142626040398768046274046866638736614559685341007508106814025662797177194925362521985223771076992994711073188248014471596987760899223936404309574541057124162147242398079713,
  399213541394684129796569149450257235093390902946442383236954816353564571636742727683988169630999396750192760419076100028514205492871220845176484924047377967677295308037171869773926458915237033999037069612380303072479324110955767969949778764644366870017093543122575183589464196189384544944683637176659187771407903643492552846421461227547039560924684300414819739495730349354035684473141397494889001139489477904281774,
  397519965129004042037809237980308670310603248909454510419367457948792357621912039195719256954953455694442355466584517792256074272919743925458401453660911387003272939970462162064859826202500424866318536793992916802388633627526815181272255584123550068406506041753328965727015673175584911748786196858695902211566571306750633268837787267258967987545740169269456521917094960529913841315728448510286610793295057423873439,
  18686917102690304329454970]

private def model_packet0 : ClippedChartReplay 128 97 7 1 where
  core := ⟨⟨(602896791/523900000:ℚ),(6145736991/2619500000:ℚ),(877/1250:ℚ),(2445134774363/10000000000000:ℚ),(1698818409521/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N128 (by decide) (127/87:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(173501/50000000:ℚ),(173501/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969814811109/10000000000000:ℚ),(2761817/100000000:ℚ),(86669/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000011109/10000000000000:ℚ),(1554409/100000000:ℚ),(173501/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9969814811109/10000000000000:ℚ),(1552957/100000000:ℚ),(2761817/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011109/10000000000000:ℚ),(1554409/100000000:ℚ),(1554409/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9969814811109/10000000000000:ℚ),(86669/25000000:ℚ),(2761817/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4969844993951/5000000000000:ℚ),(2759239/100000000:ℚ),(2759239/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 97 7 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389029275940944908067526578951377085282434599102334827075482675085865038198293938576479748709389046531413215440335306977932339649834085702406557661151427554282232443536758454751924063870142608249916833021996428994110929136605646773083080731955456 (-10224884855257920319378083/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389040788684614223120694826938041611090855564988445889836090414237814556917357992744354452135987874202676346505691734390167193737653313690194893427694153627746185641386594892104739387966038091343482507873755220102350170962805356055596235723936000 (-2556229895833678333926009/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390182243358411723504287000999849865524310556966537391747489954538927008178531868160586342239267402138999837034788036381178130542952974233777129899610993343811919942127592992408171502121582761215615035469085053433828293532767961971132956193624320 (-10228363246537170047976177/2619500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389020029280305714445635672631056415672424451258939708899569205450160970994108022324816757144167996705719102128584622727076001914509999357844668210184087548276120967806565470183333357918946510901739184774040964784214324024413241314584599518286081 (-40899427531617841959/10478000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389251638594123114357159208263244779004221633145096703492061527960899047156161512633486881063429070498047139964875411964606530769318069026155763488868905060499718289670494994918035662814636032404441335581097208117450598513681444073462968092496129 (-1022555562548515778340213/261950000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388184339533959752403434500599105461512756537956479068271049392575388230412656480044538649480042509622212077917186318569026164890727738976519211566017646174687097276268746016702615281594421928355057181824742472385240152669681118973312929642615041 (-1022233542867336510959787/261950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388167825779466480010625822619661029894746330508323026597711541385402080739551263265475922843464476213883061845580138281423957553189098631456800390631746625691534796935084514122366582535118975765665453197056405018725234235269507117349210444042497 (-10222285704526675981474047/2619500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3382063440894683946533244348546335980577625869806960305996275643787689701216189942770846056499100256788032612609075016582501732186660781846380132809198585441172788508454338101008062599975974358481821226646841015117470259745335567672823445683212546 (-10203868336923498010774047/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3388874557168557251467733917716302107456167851899165608073961562846612825636718531334285110141346285261548505829740711039334464702018089238901886123620660963347419443102292833957501385401878652334339774863431332574665685024734760199733246638723330 (-5112209014212354330124047/1309750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3389558731915074430173395154018904526512772236292852134739058504436705388004596019384154000526172601973888843818472128449073185549624489760069922175503239113803847303046411338686307034298102947970980129632596178785098390082777945981058940111171714 (-10226482205639272168024047/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389726265777700621462813073893543716684929876455645487224644313390680050870540114065173529280713610418140593832413618202471343272944156942986566212614616003495598423050405952834007650174504272408249512989319368714976274324681890987333579457831042 (-10226987559515921008374087/2619500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3389460561030709440605916637963705052062689504931068876093455834160998316215430853739429971352713137869301308206321281575588930516665963825341200219645649545698404588907134869726183432652635878709877430578092930480022457836906670385646895673921666 (-5113093021213902919549047/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389536878539647999529623165370987732265289924195779896481070502542660725862360425011473507661662794244375606204439220941545207327193789595291489633033007105255103384964380251279969911783040206275671950820625418406016383152951288741454015810449538 (-255660408022207080957501/65487500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3378540437144162754836890462264065258663188421789663518482416812395092373301637732039742072988915652063483330734212724778593002538985817164141006327784086433234501932212554463003146588433119584696366800314768950561058836011777802166572886931730562 (-5096619679556396687800953/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382279760659781940658779622002678274312281546802375608176418955002212383084083816044462159197088398340328738842167729750736308266820010660191785856223637961006298606402092997335130392009196176245521004579130697051517403935478291718247103194108034 (-5102260558418233063624047/1309750000000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (507/160:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤97) (j : Fin n) :
    Fin 97 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough97 : ∀ j : Fin 33,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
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
  by_cases h97 : j.val<97
  · let offset : Fin 33 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough97 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 97 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389029275940944908067526578951377085282434599102334827075482675085865038198293938576479748709389046531413215440335306977932339649834085702406557661151427554282232443536758454751924063870142608249916833021996428994110929136605646773083080731955456 (-10224884855257920319378083/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389040788684614223120694826938041611090855564988445889836090414237814556917357992744354452135987874202676346505691734390167193737653313690194893427694153627746185641386594892104739387966038091343482507873755220102350170962805356055596235723936000 (-2556229895833678333926009/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390182243358411723504287000999849865524310556966537391747489954538927008178531868160586342239267402138999837034788036381178130542952974233777129899610993343811919942127592992408171502121582761215615035469085053433828293532767961971132956193624320 (-10228363246537170047976177/2619500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 97 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389020029280305714445635672631056415672424451258939708899569205450160970994108022324816757144167996705719102128584622727076001914509999357844668210184087548276120967806565470183333357918946510901739184774040964784214324024413241314584599518286081 (-40899427531617841959/10478000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389251638594123114357159208263244779004221633145096703492061527960899047156161512633486881063429070498047139964875411964606530769318069026155763488868905060499718289670494994918035662814636032404441335581097208117450598513681444073462968092496129 (-1022555562548515778340213/261950000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388184339533959752403434500599105461512756537956479068271049392575388230412656480044538649480042509622212077917186318569026164890727738976519211566017646174687097276268746016702615281594421928355057181824742472385240152669681118973312929642615041 (-1022233542867336510959787/261950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388167825779466480010625822619661029894746330508323026597711541385402080739551263265475922843464476213883061845580138281423957553189098631456800390631746625691534796935084514122366582535118975765665453197056405018725234235269507117349210444042497 (-10222285704526675981474047/2619500000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 97 7 1 :=
  .split 0 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 97 7 1 :=
  .leaf (decodeClippedLeaf 16 3382063440894683946533244348546335980577625869806960305996275643787689701216189942770846056499100256788032612609075016582501732186660781846380132809198585441172788508454338101008062599975974358481821226646841015117470259745335567672823445683212546 (-10203868336923498010774047/2619500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 97 7 1 :=
  .split 1 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 97 7 1 :=
  .leaf (decodeClippedLeaf 16 3388874557168557251467733917716302107456167851899165608073961562846612825636718531334285110141346285261548505829740711039334464702018089238901886123620660963347419443102292833957501385401878652334339774863431332574665685024734760199733246638723330 (-5112209014212354330124047/1309750000000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 97 7 1 :=
  .split 2 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 97 7 1 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3389558731915074430173395154018904526512772236292852134739058504436705388004596019384154000526172601973888843818472128449073185549624489760069922175503239113803847303046411338686307034298102947970980129632596178785098390082777945981058940111171714 (-10226482205639272168024047/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389726265777700621462813073893543716684929876455645487224644313390680050870540114065173529280713610418140593832413618202471343272944156942986566212614616003495598423050405952834007650174504272408249512989319368714976274324681890987333579457831042 (-10226987559515921008374087/2619500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3389460561030709440605916637963705052062689504931068876093455834160998316215430853739429971352713137869301308206321281575588930516665963825341200219645649545698404588907134869726183432652635878709877430578092930480022457836906670385646895673921666 (-5113093021213902919549047/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389536878539647999529623165370987732265289924195779896481070502542660725862360425011473507661662794244375606204439220941545207327193789595291489633033007105255103384964380251279969911783040206275671950820625418406016383152951288741454015810449538 (-255660408022207080957501/65487500000000000000000:ℚ) true)))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 97 7 1 :=
  .leaf (decodeClippedLeaf 16 3378540437144162754836890462264065258663188421789663518482416812395092373301637732039742072988915652063483330734212724778593002538985817164141006327784086433234501932212554463003146588433119584696366800314768950561058836011777802166572886931730562 (-5096619679556396687800953/1309750000000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 97 7 1 :=
  .split 1 true packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 97 7 1 :=
  .leaf (decodeClippedLeaf 16 3382279760659781940658779622002678274312281546802375608176418955002212383084083816044462159197088398340328738842167729750736308266820010660191785856223637961006298606402092997335130392009196176245521004579130697051517403935478291718247103194108034 (-5102260558418233063624047/1309750000000000000000000:ℚ) true)

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 97 7 1 :=
  .split 2 true packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 97 7 1 :=
  .split 0 true packedTree6_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree11OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree12_packet0 from rfl]
  exact packedTree12OK_packet0

private theorem numeric310Signed330BoxG2S11Grouped4Support16 (p : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(507/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (507/160:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG2S11Grouped4Support16 (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((6145736991/2619500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((602896791/523900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12445134774363/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)=(12445134774363/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(3535988295971/2500000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)+(((1698818409521/10000000000000:ℚ):ℚ):ℝ)=(3535988295971/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (507/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12445134774363/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(507/160:ℚ)) ⟨12445134774363, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3535988295971/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(507/160:ℚ)) ⟨3535988295971, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG2S11Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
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

private def supportWords_packet1 : Array ℕ := #[938187939139505933416507119543990215594898699919025469531219378324154972055755823883020472197671807010959358745119297704911140351843821578156969132833575358796958286103296461525055520995442560108207000021200005627214005361709566603094177220606154916753754680580597340100384584113283000030431443579435984519294939894288656152746978118446268311082941823347114886815575761632468268369139824290405269804482627262362838,
  392600694316156040729088719574869735518830730040138062192094618522309550100745174462357296785646408968814817964085182742059820020607995442700811249458806620068057816818445033515120509546265833115007398733563309005581403598665581741375349852961311573586588620110111802151706673883318292649180386861339486789500474577671828634314361924897454600179064732803651522940669989387684549688771352967434423944524423546445154,
  939538435621105010277323268937955806031736185416085659388344858144903992801358863878990369950733879132578506276371867422843264974587543093489447050480955506518388845734908210635472278608636516942234629931708428628034003832540489386690438930123997390194491782740516731565944444103258427767763805833063364615004375132682187228541865693243833066507745084017713264620741359731633303791292987818341037113075874913155821,
  394312320934487188960960220435015544363112436097321719580253814429007534546976855061967667085286892786653999730594588090386785492755289141333319977714611806472410597539070905182937966434634013333289822527711723076100724772586410478753493359359542634044126911670227449456975585721923497487194191261763174926306353749182094771603214439276293592819068185593314349104080157192103708313114152599489197757653144416677840,
  401053001189673128377694503902529504619535713912311953044434250594427994975589519173089185846930267041525117891263277396033015931965375735205453604958061100126206678469849542098155217739781024234230866415368967889432738522185604678546289847644888925050146810268700665595490726234302192400226046830814490577770991428395737679656342311744851588835816405275364742895744793016758668119255617077290489477935498016376967,
  925839696756452707718671002794584947243489941868451675272480186814199212835942952524172015646508599797160537674876238768799274383425985362439122065725382783573545824280522057997137044971383030049731319048970503903399681683094152239335001610070075729430099874977335628654319270711376163632647654948291247410715797489728059054619238667249462484842762388116000999514474938517479870703634840744068674720588581064505226,
  154589452698074699300828327567680348853016933436318002314912012071393526542946079403273405392068753758197524562555758950292852005725343929298893413790506448860768171836561521632240949466417958093241294061480693853317981103302448400750390401974820170695814818701206635780881049451499761968841035021011656339028090569272232775422548510830376613564627763337220274333]

private def model_packet1 : ClippedChartReplay 64 110 7 1 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP509D160N64 (by decide) (509/349:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(341849/100000000:ℚ),(341849/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(2734183/100000000:ℚ),(341531/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000351/10000000000000:ℚ),(48063/3125000:ℚ),(341849/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(384149/25000000:ℚ),(2734183/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000351/10000000000000:ℚ),(48063/3125000:ℚ),(48063/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(341531/100000000:ℚ),(2734183/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1242531340591/1250000000000:ℚ),(2731661/100000000:ℚ),(2731661/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 110 7 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399775927264511618861386148971069954241346164988599399348395681271508865139875149155738521194772572003438904874706563924968033153592781031662139590123474108247053586224595029332575433309483255123983605038610406701735523712823313762322206784311552 (-770815450960971907438269/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399562889412767630561910173384715376240430537811063010831664169446332379672078355729149802668612546710018380705667856939499665061007603728364146624743769552806215027928219602264888764989738714199410937535212028502661251892474645728226434050723969 (-770767141748755742926731/196850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3398999806850228508175240076549215417065137828163077899638651153684897242491094196717884351176336453843540466373320458203823923105801188339009827778680209427951159283047538674591913858861175734616368020925669761093395566577287660963308569350459648 (-1541278980073338441190881/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398828782698797573626290788579176777729172369902569776230285685098611788152466360093771909999269793706449928392066393819117910556566308619374673097639398593781162383535447547078358685090692969867217198313491716364737814856717932164800410844483840 (-1541201405897345399923107/393700000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399881339195800274839105288163052646827052148414113310946762701569242162134498797554776177516351876368466528066135183681901008204383305704736274798770770021292384373113743826868051439730190690481898451863301161756054773206658677440735587862810752 (-1541678680468882958486043/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399820545657962646339527137115022704031494379453581723433869308474203948841213988753581553469942012652514682088634810902297442865412293949879556054119514713788713019399929728777594593374484469747963217486326660789934058100677298515202219585392897 (-192706389824255977834461/49212500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399032183185931900387471498084448697305331096851599511948446549568403562111561858981065611941008086625185485079781370628400459825578927882838962598055088227622612467537292793649278236723673879691448308160917006916851849641639653260252121615913217 (-192661703900805682983039/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399062762283369927261562197763082188780242954179708995146091641267873200338740573326693031819105510091612081789103016446476417314846891845727208838834723397357645223197059281230386021451200812827122663439160766607117903526309235289404590875300097 (-1541307513446302170397419/393700000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3386799137676323059597841468120267507552588009157181046240156779038093836345569963994831998215651139842514039421925544805861672078693578145018143893304082041097297681362360909716368777063618008458433088300524436220578856058667015005562572630479106 (-767873290010713580362419/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396177413459923548379660190582511211180219391707767400937266339898840363883877947370363904412513416124790708116225366963805825233347172381044215689074580524162922403678878008313564053172140377925400025598622346931993264992748711720628795038322946 (-1539999178582943821117581/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400381909123031035178612654454550333037158365158843299822174515055504301278492361148957217869132933776915846594172639582494674369917189878789821596495692316853047445182199169503802091690377185661227562753471131024610400955685057840095191053480066 (-1541905678051502130523269/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400463592299833780927675959809920099381078346755779423838361396144752122422458777512963967939628837331292089045379799225642903896050179536193016875773367808299739793878070216387185109254171085472137652553786307676587120993598297900670842292170882 (-1541942739638239538431731/393700000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400296865892080644587843971735902926405701748145793510905719943846585442237255424173785115129717826080628248611055190285553953753826981974272559306149574701894138888933739423097484789137260684193079644229593578812644372265526260630135470181871746 (-1541867137038921819202581/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400374615982245175082491948409748430975823598697894278045414214181518510262092057548717605429323534863639584194183037804743482419790003132945230658130285177703345556401421543498609182185612724753496961368277677957635768809898430750735810989572226 (-77095119520484008209/19685000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3387605654859525320172320495705866985665408914293292907389860772413885612288147652081927213047340319218250042243680145428576470163435827171700403821291838505756014294051269431422929014991838951041812667426931292538796862030470716267901084724973827 (-1536112316073618757327581/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3398393642663189054354984263993096700989621756814463362305852908968472887328664079129850346922222065346959563646776264780352687657753764151875632760055187201859190644156399024308530622149793464349691024182981473039735268610095889794912821078216963 (-770502056761286884702581/196850000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤110) (j : Fin n) :
    Fin 110 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
  decide +kernel

private theorem supportThrough110 : ∀ j : Fin 46,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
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
  by_cases h110 : j.val<110
  · let offset : Fin 46 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough110 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 110 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399775927264511618861386148971069954241346164988599399348395681271508865139875149155738521194772572003438904874706563924968033153592781031662139590123474108247053586224595029332575433309483255123983605038610406701735523712823313762322206784311552 (-770815450960971907438269/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399562889412767630561910173384715376240430537811063010831664169446332379672078355729149802668612546710018380705667856939499665061007603728364146624743769552806215027928219602264888764989738714199410937535212028502661251892474645728226434050723969 (-770767141748755742926731/196850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3398999806850228508175240076549215417065137828163077899638651153684897242491094196717884351176336453843540466373320458203823923105801188339009827778680209427951159283047538674591913858861175734616368020925669761093395566577287660963308569350459648 (-1541278980073338441190881/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398828782698797573626290788579176777729172369902569776230285685098611788152466360093771909999269793706449928392066393819117910556566308619374673097639398593781162383535447547078358685090692969867217198313491716364737814856717932164800410844483840 (-1541201405897345399923107/393700000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 110 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399881339195800274839105288163052646827052148414113310946762701569242162134498797554776177516351876368466528066135183681901008204383305704736274798770770021292384373113743826868051439730190690481898451863301161756054773206658677440735587862810752 (-1541678680468882958486043/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399820545657962646339527137115022704031494379453581723433869308474203948841213988753581553469942012652514682088634810902297442865412293949879556054119514713788713019399929728777594593374484469747963217486326660789934058100677298515202219585392897 (-192706389824255977834461/49212500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399032183185931900387471498084448697305331096851599511948446549568403562111561858981065611941008086625185485079781370628400459825578927882838962598055088227622612467537292793649278236723673879691448308160917006916851849641639653260252121615913217 (-192661703900805682983039/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399062762283369927261562197763082188780242954179708995146091641267873200338740573326693031819105510091612081789103016446476417314846891845727208838834723397357645223197059281230386021451200812827122663439160766607117903526309235289404590875300097 (-1541307513446302170397419/393700000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 110 7 1 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 110 7 1 :=
  .leaf (decodeClippedLeaf 16 3386799137676323059597841468120267507552588009157181046240156779038093836345569963994831998215651139842514039421925544805861672078693578145018143893304082041097297681362360909716368777063618008458433088300524436220578856058667015005562572630479106 (-767873290010713580362419/196850000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 110 7 1 :=
  .split 1 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 110 7 1 :=
  .leaf (decodeClippedLeaf 16 3396177413459923548379660190582511211180219391707767400937266339898840363883877947370363904412513416124790708116225366963805825233347172381044215689074580524162922403678878008313564053172140377925400025598622346931993264992748711720628795038322946 (-1539999178582943821117581/393700000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 110 7 1 :=
  .split 2 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 110 7 1 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400381909123031035178612654454550333037158365158843299822174515055504301278492361148957217869132933776915846594172639582494674369917189878789821596495692316853047445182199169503802091690377185661227562753471131024610400955685057840095191053480066 (-1541905678051502130523269/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400463592299833780927675959809920099381078346755779423838361396144752122422458777512963967939628837331292089045379799225642903896050179536193016875773367808299739793878070216387185109254171085472137652553786307676587120993598297900670842292170882 (-1541942739638239538431731/393700000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400296865892080644587843971735902926405701748145793510905719943846585442237255424173785115129717826080628248611055190285553953753826981974272559306149574701894138888933739423097484789137260684193079644229593578812644372265526260630135470181871746 (-1541867137038921819202581/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400374615982245175082491948409748430975823598697894278045414214181518510262092057548717605429323534863639584194183037804743482419790003132945230658130285177703345556401421543498609182185612724753496961368277677957635768809898430750735810989572226 (-77095119520484008209/19685000000000000000:ℚ) true)))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 110 7 1 :=
  .leaf (decodeClippedLeaf 16 3387605654859525320172320495705866985665408914293292907389860772413885612288147652081927213047340319218250042243680145428576470163435827171700403821291838505756014294051269431422929014991838951041812667426931292538796862030470716267901084724973827 (-1536112316073618757327581/393700000000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 110 7 1 :=
  .split 1 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 110 7 1 :=
  .leaf (decodeClippedLeaf 16 3398393642663189054354984263993096700989621756814463362305852908968472887328664079129850346922222065346959563646776264780352687657753764151875632760055187201859190644156399024308530622149793464349691024182981473039735268610095889794912821078216963 (-770502056761286884702581/196850000000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 110 7 1 :=
  .split 2 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 110 7 1 :=
  .split 0 true packedTree6_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree11OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree12_packet1 from rfl]
  exact packedTree12OK_packet1

private theorem numeric310Signed330BoxG2S12Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (127/40:ℚ) (509/160:ℚ) (509/349:ℚ) supportGrid310SharedP509D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP509D160N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG2S12Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG2S12Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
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

private def supportWords_packet2 : Array ℕ := #[866695918113421190992659415671346389043292931066041209799722754922532766145679837864960158024957398105888349799221501618808096908084901645220925533948986589633070079222429388176183943024368396036770938838247831364372417450484322021362346551034520017471996388298241074479443297023700424150276100020081018654273197674996348731320665282926982649192833168402472416101582817044290390257042550228511895096206726840298752,
  394450125445929746714738794873705134960520484859093433972389830498932688365231231191924421012452931092568031083524814977432959711595203728436735290652274253299883718864219881011412686504430465745073751060435552810831470534098866441088611854272956918037750150915013947724631668228848371679031614850874050422652791416348160956354566210861953797107230837095714953973417479846309409019655176191850705261735600623869839,
  973724476274530696979035204059814998789000310899251130428865758706321498200856591390121349585428390016478074371741442827230273969830096791054782132319430405457189377571313475582545541473229992253683259449433156760446870749529528649863336623179362620495566967752644669786902451361799448447924011891427128124777143362427936299015178931498009552476348677216010057789212172610795595044317624380884238534870424815003013,
  974761591912480007513088760751530223858396805835952290326629898467039907069110491047136634480656659828943402524613824886912814599207078388740910639720619402585829348541070740495829327640684220551008153748189552487104014427148974467555017703621125729479881227788044134660083160051808423906192468599951316480383618554783658722084500287475259903299398399832182118299887522168204653268492960739579739176202713323053239,
  986517072282330917685341496136542982304287318336433457687467952006213263582759436169233144894570708702333366642934144399302119763851813266145347191790119838815422620405606811692415327609726415268314136907552905916171579326077744298282759252936932241923193039127916250178943399670625354015386741172931843192644910479050599994563395750784833311734624837977551785454071802990050754767331776437591965478307529155563991,
  981433566535813369985249269438132204948193736888516273212327429469072025338252468473921394166287333250417565680749789220737359568425922979924334522444763182081010653654944344814224948984108661625350765068871055389261443241776999227177107997545357642642238648138013431976904999129958477744291043369475416251784292813974483715997978791317882584365153708268682919225324354886227040368810765179488339443971384605984870,
  1906491249248875152929425909683515942252311779466515803141266040274747064181969708202344993113295650941999753025439285043996983578831801283851207996527687676086704606740340818123834388479817996470449999982387775252982632977851792377599384035137590865879778492]

private def model_packet2 : ClippedChartReplay 128 106 7 1 where
  core := ⟨⟨(1822282051/1577900000:ℚ),(18421894251/7889500000:ℚ),(877/1250:ℚ),(486888536529/2000000000000:ℚ),(845127746339/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP51D16N128 (by decide) (51/35:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001011/2000000000000:ℚ),(336773/100000000:ℚ),(336773/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1994074861011/2000000000000:ℚ),(2706829/100000000:ℚ),(67293/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001011/2000000000000:ℚ),(1521801/100000000:ℚ),(336773/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994074861011/2000000000000:ℚ),(1520413/100000000:ℚ),(2706829/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000589/10000000000000:ℚ),(1521801/100000000:ℚ),(1521801/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994074861011/2000000000000:ℚ),(67293/20000000:ℚ),(2706829/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9940806454709/10000000000000:ℚ),(2704361/100000000:ℚ),(2704361/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 106 7 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410544562198161371994240645588035640895253816065569844543070090198842021072182716661252148095677862637016302625864948772774251031729514312371388651129307697691263597636093088422833494533941948185319380946703532082289488964942297992651832058687744 (-6198233207784579404616837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410381847017840416664674479490125674198951877585033535003256655914048132279966968094769384727586024994477901905448929143711692964848912747772483196371723344212512342368514068874701033645333815790666082695817656313754904322788620112334496880374016 (-6197937534149665114566837/1577900000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409802198606944477014603761866989085620765223643721811988544244513126058623757548944604831009566171480687707432419155090936025312830397948257611908657205456155103398947499865245514255117998309270979354816345339239632457018776582475975771650502912 (-3098441991747100495902279/788950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409646646332752408100660404289416493379117341718482375002234609493712231005170180675834860398236146271143261583394197546967183811606151446209709678388147980029001321033778416878885461444407490897703111226486382010345017718426527959278183978315905 (-6196601430360030107826837/1577900000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410586341476092392775555073705007526618372841665513147459310112502543756455058696396054677677738686948618684318221748349753170676879860652954903026567054967459632173850598568288291017318527319376920321432666885054307255610910756370111329080684801 (-6198309132882512573286837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410942845825869208093634536951472541065674085423155430543364020847403928163791628612713484931155096266242792513418775990467586008619528425974721295085192130834840526108663206548109207932010367190893062388897710536390452426603861591143062488461569 (-3099478529157587550687279/788950000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409799072975179403033017086612529786646792788538144478532201752018284321584666959171572468740896181805664589317279573316936633132118821646033281675763676432009814398974948825332506721231636747838857925906186475081465602119048939385475950893576449 (-3098439182190655257702279/788950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409824182217028043483990407267831774229453832736787077366693976264231064671700044441147911203118944993731674171565250945231462144546134782006356842224952557479290958671614638854915551070569161613190801827263752574873877922785698387839099605332225 (-6196923921859825912506837/1577900000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3403860216339307186934478626226485067897157477919926860079704313963461664896750528531925721991351195123315075724991243279005324799621179940473731166619780013508955586369357317345390116422804286572528844676588262125547561806474938465489194158887042 (-6186085326083256001776837/1577900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3410611763281118165515023489361609440308988797339132412731165381730954888659974620476625099823102063233659877161903620017523968789873045404638364307977352068558088452740775499803510314435588518178919006233795945255593948103292835809716681875345537 (-7747944124946655746757879/1972375000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3411175054219107695568853269610241878225618574424321648840692630058526368916807225224122928610797500904004428231620354599561759379764466117159586823452291292448463150023355859613220703746920413264853714344756286123637813281217774054494321151615106 (-3099689544695751317877279/788950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411286222522231459036362375402678306288410814566187709626431520624265807595803090067845529151248960325397270616788337603901573670242110253579054404799552423268059680868967500433571300130064782406032137771340213829632973376163396469685649462034562 (-30997905123539890451175591/7889500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3411101211168650343542045935464812185134623401990437577848027946103881670246534605419491146203444621081109099114609874405505173716434791099098531402348095374664710097739810824612281520115412704438489737878757508309028251503047991120057502282805378 (-6199244819716136697786837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411171199273263691488439459589850774124203408927314543422344452303841771249263755935610183897615762874870864346102599638070590102822157539175642069009805637881161205949720645694884175671561962743546429800045447554801964764315703091194193779953794 (-30996860243821302555075591/7889500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3399878526127211726679776429737896123408630182954131337428326537293924546056850147879597302244541233893097352513767831424389107408744226073449352943859192351817744740739380215308888507177969713674161675419528457409616934578950245860861370214776962 (-6178849131152283055506837/1577900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3404479794696006719038063480481782057844145297386935783547644369142376138565945083109141333558118041184214937123283878958044460037340209969968898937135656161362945266696675657656068550491390284743665313881143448041699152669337329657138295721414786 (-30936056386016754532042911/7889500000000000000000000:ℚ) true)))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (509/160:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤106) (j : Fin n) :
    Fin 106 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough106_packet0 : ∀ j : Fin 42,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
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
  by_cases h106 : j.val<106
  · let offset : Fin 42 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough106_packet0 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 106 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410544562198161371994240645588035640895253816065569844543070090198842021072182716661252148095677862637016302625864948772774251031729514312371388651129307697691263597636093088422833494533941948185319380946703532082289488964942297992651832058687744 (-6198233207784579404616837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410381847017840416664674479490125674198951877585033535003256655914048132279966968094769384727586024994477901905448929143711692964848912747772483196371723344212512342368514068874701033645333815790666082695817656313754904322788620112334496880374016 (-6197937534149665114566837/1577900000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409802198606944477014603761866989085620765223643721811988544244513126058623757548944604831009566171480687707432419155090936025312830397948257611908657205456155103398947499865245514255117998309270979354816345339239632457018776582475975771650502912 (-3098441991747100495902279/788950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409646646332752408100660404289416493379117341718482375002234609493712231005170180675834860398236146271143261583394197546967183811606151446209709678388147980029001321033778416878885461444407490897703111226486382010345017718426527959278183978315905 (-6196601430360030107826837/1577900000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 106 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410586341476092392775555073705007526618372841665513147459310112502543756455058696396054677677738686948618684318221748349753170676879860652954903026567054967459632173850598568288291017318527319376920321432666885054307255610910756370111329080684801 (-6198309132882512573286837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410942845825869208093634536951472541065674085423155430543364020847403928163791628612713484931155096266242792513418775990467586008619528425974721295085192130834840526108663206548109207932010367190893062388897710536390452426603861591143062488461569 (-3099478529157587550687279/788950000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3409799072975179403033017086612529786646792788538144478532201752018284321584666959171572468740896181805664589317279573316936633132118821646033281675763676432009814398974948825332506721231636747838857925906186475081465602119048939385475950893576449 (-3098439182190655257702279/788950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409824182217028043483990407267831774229453832736787077366693976264231064671700044441147911203118944993731674171565250945231462144546134782006356842224952557479290958671614638854915551070569161613190801827263752574873877922785698387839099605332225 (-6196923921859825912506837/1577900000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 106 7 1 :=
  .split 0 false packedTree0_packet2 packedTree1_packet2

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree1OK_packet2⟩

private def packedTree3_packet2 : ClippedChartTree 106 7 1 :=
  .leaf (decodeClippedLeaf 16 3403860216339307186934478626226485067897157477919926860079704313963461664896750528531925721991351195123315075724991243279005324799621179940473731166619780013508955586369357317345390116422804286572528844676588262125547561806474938465489194158887042 (-6186085326083256001776837/1577900000000000000000000:ℚ) true)

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 106 7 1 :=
  .split 1 true packedTree2_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 106 7 1 :=
  .leaf (decodeClippedLeaf 16 3410611763281118165515023489361609440308988797339132412731165381730954888659974620476625099823102063233659877161903620017523968789873045404638364307977352068558088452740775499803510314435588518178919006233795945255593948103292835809716681875345537 (-7747944124946655746757879/1972375000000000000000000:ℚ) true)

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 106 7 1 :=
  .split 2 true packedTree4_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 106 7 1 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3411175054219107695568853269610241878225618574424321648840692630058526368916807225224122928610797500904004428231620354599561759379764466117159586823452291292448463150023355859613220703746920413264853714344756286123637813281217774054494321151615106 (-3099689544695751317877279/788950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411286222522231459036362375402678306288410814566187709626431520624265807595803090067845529151248960325397270616788337603901573670242110253579054404799552423268059680868967500433571300130064782406032137771340213829632973376163396469685649462034562 (-30997905123539890451175591/7889500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3411101211168650343542045935464812185134623401990437577848027946103881670246534605419491146203444621081109099114609874405505173716434791099098531402348095374664710097739810824612281520115412704438489737878757508309028251503047991120057502282805378 (-6199244819716136697786837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411171199273263691488439459589850774124203408927314543422344452303841771249263755935610183897615762874870864346102599638070590102822157539175642069009805637881161205949720645694884175671561962743546429800045447554801964764315703091194193779953794 (-30996860243821302555075591/7889500000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 106 7 1 :=
  .leaf (decodeClippedLeaf 16 3399878526127211726679776429737896123408630182954131337428326537293924546056850147879597302244541233893097352513767831424389107408744226073449352943859192351817744740739380215308888507177969713674161675419528457409616934578950245860861370214776962 (-6178849131152283055506837/1577900000000000000000000:ℚ) true)

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet2 : ClippedChartTree 106 7 1 :=
  .split 1 true packedTree7_packet2 packedTree8_packet2

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet2,packedTree8OK_packet2⟩

private def packedTree10_packet2 : ClippedChartTree 106 7 1 :=
  .leaf (decodeClippedLeaf 16 3404479794696006719038063480481782057844145297386935783547644369142376138565945083109141333558118041184214937123283878958044460037340209969968898937135656161362945266696675657656068550491390284743665313881143448041699152669337329657138295721414786 (-30936056386016754532042911/7889500000000000000000000:ℚ) true)

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet2 : ClippedChartTree 106 7 1 :=
  .split 2 true packedTree9_packet2 packedTree10_packet2

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet2,packedTree10OK_packet2⟩

private def packedTree12_packet2 : ClippedChartTree 106 7 1 :=
  .split 0 true packedTree6_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree11OK_packet2⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree12_packet2 from rfl]
  exact packedTree12OK_packet2

private theorem numeric310Signed330BoxG2S13Grouped4Support16 (p : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(509/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (509/160:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N128,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG2S13Grouped4Support16 (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18421894251/7889500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((1822282051/1577900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(2486888536529/2000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)=(2486888536529/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(14124698175323/10000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)+(((845127746339/5000000000000:ℚ):ℚ):ℝ)=(14124698175323/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (509/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2486888536529/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(509/160:ℚ)) ⟨2486888536529, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14124698175323/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(509/160:ℚ)) ⟨14124698175323, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG2S13Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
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

private def supportWords_packet3 : Array ℕ := #[936001535140161646054380576110610088250426723049662822764476770885412882516541180019811438243539143106800776292808992315703962535905077807745399169272222186631305320117336207111861683359951663151424310996778143694311665354833341824462733577179925384649601775576906373956830133607701190603797629962852782649450850807840968976762737156036944272088210030783718952867507578683358015245300912710736262998519672325353739,
  862575753703319347686461657085662602200015939933747316267401602517578826021820089674214724196985074222399212019075180726267742356135982301616915728540563192600300329140554465319601083922135474373816842247873635716532862139110677039281020166356860139539593236526009804244952162222808106867831002888671220511736700053910774694067564715570657852507008886745234395317336158372819277553963873391658550075709617549143405,
  859677761195524579714939842504600185386689221039379762700367736927755517352355003292661600200497070200054090331135340764104412771923496047201263967362971046396707293177152643940449578163736651666284139330672370044575879174386688189576151890671373152798173801552677629312711323436590038666638838282227886322409122100140710460749133473308061817757907444870782552722494385326340458883403298027259834037736746743455514,
  397474286267575802091306328606737430966677435524646178442610743010078757424492391864294004708542102790318413224567381986937880453147246864781555397646029290108571151161824530276754382101447780847738470434440299359327651378670162770345961720390442389658174146861578128556157669990291216565023189892930120999066943596545928793155036519531432628225819596259443089728060095696901866447628892143162680531127445805675550,
  403203175452767472554289813291053921070236783089584935845867577511009254360575384425480520100320326631489027740895481745265312234148126239996067400279522568571770232689147231657072045222025871521667923482112918311703673063870484447134607737056653568974179940220792074292686311620307760143496330039896394590780965763928030635125623582994054872223945626722468948151937017373099720130171684808962701887485019879520669,
  925539531133356296424251499740147064760014106083598509609605656477300853380521509517641607217057395831570955169844693116399455519566411077958697633625742251156135495412682448744707347522841534242617293342250774400283955416594932870491385280047600139838223054106632800957009121580785243920829904952973609853372193437545650456360708405896480965066949598189224571299335767900265831595078688774047411562632744346318147,
  4596989650432571972357407661214165504739802826284416816299562239988481295540304829491448200779120881807089967443468100183757988928556374286114431260913267479021220628859016482860134366224441451275030268852287447817888315808525780326837376117771079213435476550]

private def model_packet3 : ClippedChartReplay 64 106 7 1 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP511D160N64 (by decide) (511/351:ℚ) supportWords_packet3[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(13271/4000000:ℚ),(13271/4000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(49853251571/50000000000:ℚ),(10719/400000:ℚ),(165737/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000011329/10000000000000:ℚ),(752881/50000000:ℚ),(13271/4000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985325161271/5000000000000:ℚ),(300881/20000000:ℚ),(10719/400000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011329/10000000000000:ℚ),(752881/50000000:ℚ),(752881/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(49853251571/50000000000:ℚ),(165737/50000000:ℚ),(10719/400000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(24853392973/25000000000:ℚ),(2677337/100000000:ℚ),(2677337/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 106 7 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421353830344761804559751614856286893378752877137686804862409245533120536758005147709110253367401439294026801797421491332020246532925909588070901659559158851450100802149115756653656184466439919826876527093240509855391406841116408570124503352086784 (-1038348895063221993933657/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421080337565288012935945384908661797209885384137470264774989472436843235905230630833766827506069018655018550687263407252891286068650508895730258225495728321092899168007231139772431353678475348516808923703265601297371812975848305437722345863315585 (-519132947464006187061219/131750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420593416230100216378965472810004332029561352794240862272692223545078712081106983133203166046679596037037325828437555066978534519695276373087811218252122196229182454682848245983319224560831131364214697451767638226454799212000902962966489723572480 (-1038118140763992009451419/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420398663324183083196023728321395390403395273373354268180069044857878354889157795118788041371816829234570039221891339889740517737824386728912141235404610737007646304539525947658506462469420158324402165055215262676338975283845602963984928931537025 (-5190295121915254320549/1317500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421379278196718468888489369988626257261969202518259095376193242942527467543830915942190720325736559090186936987112268792961610057172926326172689766817469954218498490924371599067200440410649284315559182683900409229843005681988486561174803886903553 (-5191783075949423977299/1317500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421480157961947076440611967864777843147906574113547375660135128568687811466942702746513472085222741361044483292580103901087653552125955605009868244255867064713441273464862634904788830831460568410423892373771351364619774880770350262434288198488321 (-648992020956017309019/164687500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420587946374510325996144890375483184769230800580833914760084470662231219653403627502346532719671894382179680120309695974256931559777398568810408196426003583571268157547242715312876367574781916686221665187008168792646030993004571321043317705937153 (-64882279911433263/16468750000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420636758323913330689739748315991714746558440846962825370096382996606859012732960313237905022426744341531598409570048710780128699946633836386626640611203440686223104757335692333206676657553589422299832178710556604984111566837026356748323990016257 (-2595328272493054910049/658750000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3409795791061825551713161687250631383762444089100178024666910152416686669838549556592262327344123707845036928426911288183422227217926992617868439136535293340781210960309391118415124896343800008773982743026738257990009722872117544852763698950574338 (-2587102873368757958997/658750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3415792706307739953108334555381779808576029753276068087225331311659287677351865501384618026444726275280310769339166023534901152096104843576395903492001695767725336862311318896090182584882002223456780863011453662389415299304023354417999869953503363 (-1036661142018476139898749/263500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421939209080560725914430475259926793379556958942608496964214003137288550613719813858484563063101580964792699899214837078503948424148260368604802909445975787948739983908799030909373488253863616059123980938483283119721297372743549004207732041240706 (-1038526559143888001700051/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422035139928827722974470359609179941516050805990061080499353276868693655056579043267346587939681808434224259303456126151597756184638173489262810365608929067800106257541687451066444211859916561859450118305425244498865588039156852945388370145005698 (-103855568766981561569607/26350000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421875654567997815355425814441108342818168983162462515399421988805582519296073834997129073808808486557970813054646789860411855816703856172440254451985370998512968662044550392234569157509485879734517411483382477733318222451326425100897674274939010 (-1038507291055500153000051/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421971897979440970472615663878801493924802004103499107129780630460307789379679910955056432485025023971759379155152209072131202877212195116965853055629540595675902579609896778659095420417586346294467010300640696406759465544971847668810517462642818 (-81135662921210563491/20585937500000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3410204206945839967685258366726274746941308446357384434426133340954909154401507960201700660302994087386590685125473887331741317542875954172018211164871607531913874883914444709450194638462821305949672267902736073297322245373961649469231371372507266 (-20699302177246172571/5270000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3418512917586247027619840475707283873528114973264911689553667182633724104054966620767812721439694394338935929597283370969453733734775367614700847506301626005703657822118898924304752800723352847952418051065064782491739411735163178911526169399267587 (-1037486755237945068597447/263500000000000000000000:ℚ) true)))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (51/16:ℚ) := by
  decide +kernel

private def supportIndex_packet3 {n : ℕ} (start : ℕ) (bound : start+n≤106) (j : Fin n) :
    Fin 106 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet3 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex_packet3 0 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough106_packet1 : ∀ j : Fin 42,((model_packet3.core.support (supportIndex_packet3 64 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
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
  by_cases h106 : j.val<106
  · let offset : Fin 42 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet3 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough106_packet1 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet3 : ClippedChartTree 106 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421353830344761804559751614856286893378752877137686804862409245533120536758005147709110253367401439294026801797421491332020246532925909588070901659559158851450100802149115756653656184466439919826876527093240509855391406841116408570124503352086784 (-1038348895063221993933657/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421080337565288012935945384908661797209885384137470264774989472436843235905230630833766827506069018655018550687263407252891286068650508895730258225495728321092899168007231139772431353678475348516808923703265601297371812975848305437722345863315585 (-519132947464006187061219/131750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420593416230100216378965472810004332029561352794240862272692223545078712081106983133203166046679596037037325828437555066978534519695276373087811218252122196229182454682848245983319224560831131364214697451767638226454799212000902962966489723572480 (-1038118140763992009451419/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420398663324183083196023728321395390403395273373354268180069044857878354889157795118788041371816829234570039221891339889740517737824386728912141235404610737007646304539525947658506462469420158324402165055215262676338975283845602963984928931537025 (-5190295121915254320549/1317500000000000000000:ℚ) true)))

private theorem packedTree0OK_packet3 : packedTree0_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet3 : ClippedChartTree 106 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421379278196718468888489369988626257261969202518259095376193242942527467543830915942190720325736559090186936987112268792961610057172926326172689766817469954218498490924371599067200440410649284315559182683900409229843005681988486561174803886903553 (-5191783075949423977299/1317500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421480157961947076440611967864777843147906574113547375660135128568687811466942702746513472085222741361044483292580103901087653552125955605009868244255867064713441273464862634904788830831460568410423892373771351364619774880770350262434288198488321 (-648992020956017309019/164687500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420587946374510325996144890375483184769230800580833914760084470662231219653403627502346532719671894382179680120309695974256931559777398568810408196426003583571268157547242715312876367574781916686221665187008168792646030993004571321043317705937153 (-64882279911433263/16468750000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420636758323913330689739748315991714746558440846962825370096382996606859012732960313237905022426744341531598409570048710780128699946633836386626640611203440686223104757335692333206676657553589422299832178710556604984111566837026356748323990016257 (-2595328272493054910049/658750000000000000000:ℚ) true)))

private theorem packedTree1OK_packet3 : packedTree1_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet3 : ClippedChartTree 106 7 1 :=
  .split 0 false packedTree0_packet3 packedTree1_packet3

private theorem packedTree2OK_packet3 : packedTree2_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet3,packedTree1OK_packet3⟩

private def packedTree3_packet3 : ClippedChartTree 106 7 1 :=
  .leaf (decodeClippedLeaf 16 3409795791061825551713161687250631383762444089100178024666910152416686669838549556592262327344123707845036928426911288183422227217926992617868439136535293340781210960309391118415124896343800008773982743026738257990009722872117544852763698950574338 (-2587102873368757958997/658750000000000000000:ℚ) true)

private theorem packedTree3OK_packet3 : packedTree3_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet3 : ClippedChartTree 106 7 1 :=
  .split 1 true packedTree2_packet3 packedTree3_packet3

private theorem packedTree4OK_packet3 : packedTree4_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet3,packedTree3OK_packet3⟩

private def packedTree5_packet3 : ClippedChartTree 106 7 1 :=
  .leaf (decodeClippedLeaf 16 3415792706307739953108334555381779808576029753276068087225331311659287677351865501384618026444726275280310769339166023534901152096104843576395903492001695767725336862311318896090182584882002223456780863011453662389415299304023354417999869953503363 (-1036661142018476139898749/263500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet3 : packedTree5_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet3 : ClippedChartTree 106 7 1 :=
  .split 2 true packedTree4_packet3 packedTree5_packet3

private theorem packedTree6OK_packet3 : packedTree6_packet3.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet3,packedTree5OK_packet3⟩

private def packedTree7_packet3 : ClippedChartTree 106 7 1 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421939209080560725914430475259926793379556958942608496964214003137288550613719813858484563063101580964792699899214837078503948424148260368604802909445975787948739983908799030909373488253863616059123980938483283119721297372743549004207732041240706 (-1038526559143888001700051/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422035139928827722974470359609179941516050805990061080499353276868693655056579043267346587939681808434224259303456126151597756184638173489262810365608929067800106257541687451066444211859916561859450118305425244498865588039156852945388370145005698 (-103855568766981561569607/26350000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421875654567997815355425814441108342818168983162462515399421988805582519296073834997129073808808486557970813054646789860411855816703856172440254451985370998512968662044550392234569157509485879734517411483382477733318222451326425100897674274939010 (-1038507291055500153000051/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421971897979440970472615663878801493924802004103499107129780630460307789379679910955056432485025023971759379155152209072131202877212195116965853055629540595675902579609896778659095420417586346294467010300640696406759465544971847668810517462642818 (-81135662921210563491/20585937500000000000:ℚ) true)))

private theorem packedTree7OK_packet3 : packedTree7_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet3 : ClippedChartTree 106 7 1 :=
  .leaf (decodeClippedLeaf 16 3410204206945839967685258366726274746941308446357384434426133340954909154401507960201700660302994087386590685125473887331741317542875954172018211164871607531913874883914444709450194638462821305949672267902736073297322245373961649469231371372507266 (-20699302177246172571/5270000000000000000:ℚ) true)

private theorem packedTree8OK_packet3 : packedTree8_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet3 : ClippedChartTree 106 7 1 :=
  .split 1 true packedTree7_packet3 packedTree8_packet3

private theorem packedTree9OK_packet3 : packedTree9_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet3,packedTree8OK_packet3⟩

private def packedTree10_packet3 : ClippedChartTree 106 7 1 :=
  .leaf (decodeClippedLeaf 16 3418512917586247027619840475707283873528114973264911689553667182633724104054966620767812721439694394338935929597283370969453733734775367614700847506301626005703657822118898924304752800723352847952418051065064782491739411735163178911526169399267587 (-1037486755237945068597447/263500000000000000000000:ℚ) true)

private theorem packedTree10OK_packet3 : packedTree10_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet3 : ClippedChartTree 106 7 1 :=
  .split 2 true packedTree9_packet3 packedTree10_packet3

private theorem packedTree11OK_packet3 : packedTree11_packet3.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet3,packedTree10OK_packet3⟩

private def packedTree12_packet3 : ClippedChartTree 106 7 1 :=
  .split 0 true packedTree6_packet3 packedTree11_packet3

private theorem packedTree12OK_packet3 : packedTree12_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet3,packedTree11OK_packet3⟩

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet3=packedTree12_packet3 from rfl]
  exact packedTree12OK_packet3

private theorem numeric310Signed330BoxG2S14Grouped4Support16 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (51/16:ℚ) (511/160:ℚ) (511/351:ℚ) supportGrid310SharedP511D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP511D160N64,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Signed330BoxG2S14Grouped4Support16 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet3.core.signs i (model_packet3.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG2S14Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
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

private def supportWords_packet4 : Array ℕ := #[864279110864307700523870892895694563541339464663732173787630795737412693364559858963981108052868998649347251940864403125365589192938186213542456860069476514453424520216561357394150248528276358921452749058001998353845189395306970005399225444394988050849098045111549264845077828279729755505930197005677824027901122586647781033324678563550273806808059833421507818798598928210119828424054758373337281793141567776475436,
  394653262689778218434440963324294361788030512586314579579406915318726018069431524703277580140875091610687542790847426376566551669482228912143395256563349165722355393742862252317177522836411974553414223130363611141389564212733936374972349566395689110142857408178044582065959833786883298940924258259166320378967690632444012888349167763493955500543107139218483946761941245733098711279561484171957135977711458248379252,
  404487141147067702240017770246204155309681551265719688661912097247305801128981240985479059830699574054651874059088776216549836544060034226580792999728825253362789397135913192235330767548699817396266518415904887721236721667087999112474115819153367593017344266720999828872733132787272858065637651641865779284828265718576758395902876208290932555085687074061657710780874263772709321544081476139691139025706865514480469,
  973959628673442917446412254969914523982424136772344602444873715904439963236386291808997896595708894268515936325911523872684963287469311867572634718032773611262918073407685723029092267026749949720734804060950608129334246957117982859706955934528588688432998809565196494892806813441569481907329163781463960396041381352087330918015571902329311059771081512152356738819955881735398316411883168783191799535179552460341143,
  400835536713086081409597534256064274523912163458180193918916540207188670360260758712234404645702554765067264953677176407367505081400573864128179215083020858863004440006841850545609329103656121058428778243062205790932727273482967535223634989797226058397750717123441147781990209347980486646444585789745876581033270108551255409789073846516857249947883771757585377323340821961367415034365373520014122118477641957280695,
  874296460340306744190030402005341792824620402814186699446521089868608533212259231501782384296040247234025147287651742924750244293990611619190020884158673741847767031065030043296303120771484785898526603275977868132011567469097758676991507162649330468379106368817388153633383763955097921214592166449345605430636558821865738736507734505221441855233744048313342818123411964119454887055103905732302189843837397208414892,
  984768146912161961725241146607578439102166154636549882191593351448917163686437305727696320154491165650090003664902357804885110518386217596297607096104528861263616302632799225789519087456190799885257265897070218823522906986094519610746915792952367566885539715881227561556158286747996546773493833512756992657278047591918069875654715093665553994389887713904695001432254479307332948265639072734753503730002512968506380,
  1546031741583482892959179278678866175562389556615047159468016967063378330188790287575514900255176977784038028800575058643240998350]

private def model_packet4 : ClippedChartReplay 128 117 7 1 where
  core := ⟨⟨(1835873729/1584100000:ℚ),(18406577529/7920500000:ℚ),(877/1250:ℚ),(242384336479/1000000000000:ℚ),(1681776432213/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet4[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(81713/25000000:ℚ),(81713/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(623182739781/625000000000:ℚ),(530589/20000000:ℚ),(326559/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001919/2500000000000:ℚ),(744949/50000000:ℚ),(81713/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9970923834323/10000000000000:ℚ),(372143/25000000:ℚ),(530589/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001919/2500000000000:ℚ),(744949/50000000:ℚ),(744949/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623182739781/625000000000:ℚ),(326559/100000000:ℚ),(530589/20000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1242737879873/1250000000000:ℚ),(331323/12500000:ℚ),(331323/12500000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(7/10:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet4 : ClippedChartTree 117 7 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432082795801922229408230259027289149748525550523831799622384784532875960443975254121373596766130550074171307416614121817725192809265306375842098456602034160538263732072180835076352551335767733875040334688324367244820590984311652864827400105668864 (-31309423689137133643949907/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431839699791367253805920485922815443286446433792000992568487947142289288245603303198559812371293961264605252559125498676385551996488907680488214776604196502641224821364715843566813455255093350581498524375354613308603568989975227958430891922256001 (-15653602716108770104899969/3960250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431358352499493723992804453496973212388590658694178342137058405257644427843462274777413746934221255542512483842742787418615759453449517270285152527295296211527189964063970785219296460127858320322091707001899106311598080022802359207999766471553280 (-1956425891474583712398039/495031250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431153493384202414330855668156991520738011589135274366976093505720933871945693515330861826160195579525492288904640827417749999672416599727658543397210473913107099078188761184115299391527028631217629077041450204439241274688076816248123899379298433 (-31300944929427695685137217/7920500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432069746289301921457678277070213488674884906564882221317231153125711054587732929722597840108494515996221201527278930688969686591352593791207346769303164626600487961727369686161415453973896463996910817201304133801926532833400773644032415042285825 (-15654652026242292679534281/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432201700043664755934645446343391117017227346293931411140531422185647014186960927150221485402805901815667544641020483634953565297249345662806399469238238560299967207151823586157278425870225075126122247433814778890952411090035529652760602021638401 (-978453356004467206772457/247515625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431334545604214238551303684642999385908172771497631772733920153825302652522680797861412913102033915083959214391465041589741390624071813102528162647168485120610076151271148902509407209830125802703983552346206820712925763019743610535302101588947201 (-31302596864328894533000031/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431592410224861052194050552044239429206012981547110647520373771805637196537359320573391430815888596115028900960599911321405282176231147620800076343820703959736272092850466161019129701934819094517782064221927890418180292875553037172130961286148353 (-978279669477623497923039/247515625000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3424696693517870228099045032687344411966759984922329368289053977040457189067016110236028002962637114273327278129492804535513530627680118320485911025027067801370455878601808928997925935398947154806382412750250831016490316418172549096879802688016514 (-1249681684118208527432403/316820000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3431399793167316897988869106573618013169134363356443103373977847998071534308845973386263186827084553498853091593771324227238340888115517981665424542424343848371324316753332304579197022713639773119346059738786559514816489694946289668191032885555458 (-1252127671562187272084403/316820000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3430803031922505911789857488547610832264807671518910817375555827426746479853921721470030870497153111910806971737363584423996942078886681779520922291482289042000107073716098694324854377633703459549719045691445786413786354450063104087491912438734978 (-15648874143463691452009281/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3430533576417395783964188932416598664146630644249130464924783345509686205968805543932955128710417007537945830514333541598067299003498757507302186040570116031386650733390210725704037965147391825659890828803109140173778680308783362406424776084242562 (-1955955615172558425705453/495031250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3430803031922505911789863272128198266669841378828629443313386082382681088715767088141148734532483082171642850026291259024412292636465699772240384127182400329010999708907604544822961799724591181157939005824607565206622032594641356443835162456412290 (-6259549494007642712458293/1584100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3430670114431681436376245422274380830559902223667609896583579226811800519493518814333113119654381580331336251541087759466394827861300303388425268156935522410923990776978694022275463453304956196950110150745998318027818293625713342697486871374905474 (-31296534949925123364010089/7920500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3432621316108171369010166580745702489788871141206984859655417357643522847412111207954881851598509453164960716004530173365182070397404315738999669188293963874684821947003931465068131510588923929411925062117793052585999927376616750574652346544197762 (-1565716769000995054015329/396025000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3430749557572385528733078787836127262827860377525189869721239811008113920144457141992874542199583021817238696688411576015332939430828144050540828285033225163467692383763001885077568143629206410914070914954777284927715954162586813203330997996150914 (-6259452102099774859048293/1584100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3430656049088737590142623392142216404724305142481902926217126637916589293265693505983855686131100058800057840590226355986558327828599165617728696734785119459057415344988370364685871491405057739316057320080968827193146006460482022429076468296872066 (-3912050863439411472441093/990062500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3421609064225339019558093377922923294397051890969860870771347008151857082147282206803793288960870763298555022845391901010919189284933420918995807086965418327065058050575689904688474519199834663886472226731721540867149038766299706366121899643793538 (-15606937831028585771535987/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3426910135699478888807146170976803010547665369302390287439445316926259043072276526403742439239852472479376440253470573671741542282348617108143827348570419445686243806016727238000224945591037204553359958206219543796323521657077996513729916002095234 (-7815558581353212657440511/1980125000000000000000000:ℚ) true)))

private theorem cap_checked_packet4 : ∀ j,ClippedCapPowers.Valid (model_packet4.capPower j) (model_packet4.caps j) (511/160:ℚ) := by
  decide +kernel

private def supportIndex_packet4 {n : ℕ} (start : ℕ) (bound : start+n≤117) (j : Fin n) :
    Fin 117 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet4 : ∀ j : Fin 64,((model_packet4.core.support (supportIndex_packet4 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough117 : ∀ j : Fin 53,((model_packet4.core.support (supportIndex_packet4 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet4 : ∀ j,((model_packet4.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet4 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet4 offset
    rwa [atIndex] at valid
  by_cases h117 : j.val<117
  · let offset : Fin 53 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet4 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough117 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet4 : ClippedChartTree 117 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432082795801922229408230259027289149748525550523831799622384784532875960443975254121373596766130550074171307416614121817725192809265306375842098456602034160538263732072180835076352551335767733875040334688324367244820590984311652864827400105668864 (-31309423689137133643949907/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431839699791367253805920485922815443286446433792000992568487947142289288245603303198559812371293961264605252559125498676385551996488907680488214776604196502641224821364715843566813455255093350581498524375354613308603568989975227958430891922256001 (-15653602716108770104899969/3960250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431358352499493723992804453496973212388590658694178342137058405257644427843462274777413746934221255542512483842742787418615759453449517270285152527295296211527189964063970785219296460127858320322091707001899106311598080022802359207999766471553280 (-1956425891474583712398039/495031250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431153493384202414330855668156991520738011589135274366976093505720933871945693515330861826160195579525492288904640827417749999672416599727658543397210473913107099078188761184115299391527028631217629077041450204439241274688076816248123899379298433 (-31300944929427695685137217/7920500000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet4 : packedTree0_packet4.check model_packet4 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet4 : ClippedChartTree 117 7 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432069746289301921457678277070213488674884906564882221317231153125711054587732929722597840108494515996221201527278930688969686591352593791207346769303164626600487961727369686161415453973896463996910817201304133801926532833400773644032415042285825 (-15654652026242292679534281/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432201700043664755934645446343391117017227346293931411140531422185647014186960927150221485402805901815667544641020483634953565297249345662806399469238238560299967207151823586157278425870225075126122247433814778890952411090035529652760602021638401 (-978453356004467206772457/247515625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431334545604214238551303684642999385908172771497631772733920153825302652522680797861412913102033915083959214391465041589741390624071813102528162647168485120610076151271148902509407209830125802703983552346206820712925763019743610535302101588947201 (-31302596864328894533000031/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431592410224861052194050552044239429206012981547110647520373771805637196537359320573391430815888596115028900960599911321405282176231147620800076343820703959736272092850466161019129701934819094517782064221927890418180292875553037172130961286148353 (-978279669477623497923039/247515625000000000000000:ℚ) true)))

private theorem packedTree1OK_packet4 : packedTree1_packet4.check model_packet4 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet4 : ClippedChartTree 117 7 1 :=
  .split 0 false packedTree0_packet4 packedTree1_packet4

private theorem packedTree2OK_packet4 : packedTree2_packet4.check model_packet4 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet4,packedTree1OK_packet4⟩

private def packedTree3_packet4 : ClippedChartTree 117 7 1 :=
  .leaf (decodeClippedLeaf 16 3424696693517870228099045032687344411966759984922329368289053977040457189067016110236028002962637114273327278129492804535513530627680118320485911025027067801370455878601808928997925935398947154806382412750250831016490316418172549096879802688016514 (-1249681684118208527432403/316820000000000000000000:ℚ) true)

private theorem packedTree3OK_packet4 : packedTree3_packet4.check model_packet4 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet4 : ClippedChartTree 117 7 1 :=
  .split 1 true packedTree2_packet4 packedTree3_packet4

private theorem packedTree4OK_packet4 : packedTree4_packet4.check model_packet4 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet4,packedTree3OK_packet4⟩

private def packedTree5_packet4 : ClippedChartTree 117 7 1 :=
  .leaf (decodeClippedLeaf 16 3431399793167316897988869106573618013169134363356443103373977847998071534308845973386263186827084553498853091593771324227238340888115517981665424542424343848371324316753332304579197022713639773119346059738786559514816489694946289668191032885555458 (-1252127671562187272084403/316820000000000000000000:ℚ) true)

private theorem packedTree5OK_packet4 : packedTree5_packet4.check model_packet4 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet4 : ClippedChartTree 117 7 1 :=
  .split 2 true packedTree4_packet4 packedTree5_packet4

private theorem packedTree6OK_packet4 : packedTree6_packet4.check model_packet4 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet4,packedTree5OK_packet4⟩

private def packedTree7_packet4 : ClippedChartTree 117 7 1 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3430803031922505911789857488547610832264807671518910817375555827426746479853921721470030870497153111910806971737363584423996942078886681779520922291482289042000107073716098694324854377633703459549719045691445786413786354450063104087491912438734978 (-15648874143463691452009281/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3430533576417395783964188932416598664146630644249130464924783345509686205968805543932955128710417007537945830514333541598067299003498757507302186040570116031386650733390210725704037965147391825659890828803109140173778680308783362406424776084242562 (-1955955615172558425705453/495031250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3430803031922505911789863272128198266669841378828629443313386082382681088715767088141148734532483082171642850026291259024412292636465699772240384127182400329010999708907604544822961799724591181157939005824607565206622032594641356443835162456412290 (-6259549494007642712458293/1584100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3430670114431681436376245422274380830559902223667609896583579226811800519493518814333113119654381580331336251541087759466394827861300303388425268156935522410923990776978694022275463453304956196950110150745998318027818293625713342697486871374905474 (-31296534949925123364010089/7920500000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet4 : packedTree7_packet4.check model_packet4 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree8_packet4 : ClippedChartTree 117 7 1 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3432621316108171369010166580745702489788871141206984859655417357643522847412111207954881851598509453164960716004530173365182070397404315738999669188293963874684821947003931465068131510588923929411925062117793052585999927376616750574652346544197762 (-1565716769000995054015329/396025000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3430749557572385528733078787836127262827860377525189869721239811008113920144457141992874542199583021817238696688411576015332939430828144050540828285033225163467692383763001885077568143629206410914070914954777284927715954162586813203330997996150914 (-6259452102099774859048293/1584100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3430656049088737590142623392142216404724305142481902926217126637916589293265693505983855686131100058800057840590226355986558327828599165617728696734785119459057415344988370364685871491405057739316057320080968827193146006460482022429076468296872066 (-3912050863439411472441093/990062500000000000000000:ℚ) true)))

private theorem packedTree8OK_packet4 : packedTree8_packet4.check model_packet4 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree9_packet4 : ClippedChartTree 117 7 1 :=
  .split 2 false packedTree7_packet4 packedTree8_packet4

private theorem packedTree9OK_packet4 : packedTree9_packet4.check model_packet4 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet4,packedTree8OK_packet4⟩

private def packedTree10_packet4 : ClippedChartTree 117 7 1 :=
  .leaf (decodeClippedLeaf 16 3421609064225339019558093377922923294397051890969860870771347008151857082147282206803793288960870763298555022845391901010919189284933420918995807086965418327065058050575689904688474519199834663886472226731721540867149038766299706366121899643793538 (-15606937831028585771535987/3960250000000000000000000:ℚ) true)

private theorem packedTree10OK_packet4 : packedTree10_packet4.check model_packet4 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11_packet4 : ClippedChartTree 117 7 1 :=
  .split 1 true packedTree9_packet4 packedTree10_packet4

private theorem packedTree11OK_packet4 : packedTree11_packet4.check model_packet4 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet4,packedTree10OK_packet4⟩

private def packedTree12_packet4 : ClippedChartTree 117 7 1 :=
  .leaf (decodeClippedLeaf 16 3426910135699478888807146170976803010547665369302390287439445316926259043072276526403742439239852472479376440253470573671741542282348617108143827348570419445686243806016727238000224945591037204553359958206219543796323521657077996513729916002095234 (-7815558581353212657440511/1980125000000000000000000:ℚ) true)

private theorem packedTree12OK_packet4 : packedTree12_packet4.check model_packet4 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 117 7 1 :=
  .split 2 true packedTree11_packet4 packedTree12_packet4

private theorem packedTree13OK : packedTree13.check model_packet4 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet4,packedTree12OK_packet4⟩

private def packedTree14 : ClippedChartTree 117 7 1 :=
  .split 0 true packedTree6_packet4 packedTree13

private theorem packedTree14OK : packedTree14.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet4,packedTree13OK⟩

private theorem tree_checked_packet4 : tree_packet4.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet4=packedTree14 from rfl]
  exact packedTree14OK

private theorem numeric310Signed330BoxG2S15Grouped4Support16 (p : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet4.core.parameters p X model_packet4.core.orders model_packet4.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (bank : ∀ j,(model_packet4.bank j).eval (chartPoint p X)≤(model_packet4.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet4.core.orders model_packet4.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(511/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet4.core p (511/160:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet4,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet4,asRow,Row.eval]
    simp
  exact tree_packet4.sound ⟨hCore,cap_checked_packet4,bank⟩ ranges tree_checked_packet4




private theorem physical310Signed330BoxG2S15Grouped4Support16 (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet4.core.parameters.k:ℝ) (model_packet4.core.parameters.A:ℝ)
      (model_packet4.core.parameters.d:ℝ) X model_packet4.core.orders model_packet4.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet4.core.signs i (model_packet4.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet4.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18406577529/7920500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet4.core.parameters.k := by
    change (1:ℝ)<(((1835873729/1584100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet4.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)=(1242384336479/1000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)=(1242384336479/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)+(model_packet4.core.parameters.secondTail:ℝ)=(14105619797003/10000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)+(((1681776432213/10000000000000:ℚ):ℚ):ℝ)=(14105619797003/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (511/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1242384336479/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(511/160:ℚ)) ⟨1242384336479, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14105619797003/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(511/160:ℚ)) ⟨14105619797003, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG2S15Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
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
  (∀ (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((602896791/523900000:ℚ):ℝ) ((6145736991/2619500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1822282051/1577900000:ℚ):ℝ) ((18421894251/7889500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((60969263/52700000:ℚ):ℝ) ((613807863/263500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1835873729/1584100000:ℚ):ℝ) ((18406577529/7920500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 1+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG2S11Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG2S12Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG2S13Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG2S14Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG2S15Grouped4Support16⟩

#print axioms solution
