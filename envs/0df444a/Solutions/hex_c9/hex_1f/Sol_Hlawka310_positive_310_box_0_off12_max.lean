-- Prove2me | solution 1 for Hlawka310.positive_310_box_0_off12_max
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T18:12:53.690934+00:00
-- url     : https://prove2.me/submissions/52126382-8745-4738-bcd5-639b72cd1bb8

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def positive310Order (cyclic : Bool) : Fin 3 → Fin 3 → Fin 3 :=
  if cyclic then ![![0,1,2],![1,2,0],![2,0,1]]
  else ![![0,1,2],![1,0,2],![2,0,1]]







end HlawkaSchatten.MiddlePrimal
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

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩



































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

private theorem supportGridValid310SharedP25D8N64 : supportGrid310SharedP25D8N64.Valid (25/17:ℚ) (25/17:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[959041846973620678110795907248260852193208330956453663763366233415663135542254941128559920499302506737129893598446626207366006186900330382430218189792218664628519559502596729252624868762268859587918678806341089028560464439648080714245771792822388220488988611906929063785131451830471983936974958026242767814588154520867726716327422214068658918236248468003208416002259330333080770505552740382984941318609924018412896,
  385348619942021021284868603175149363481232630556517390176013419250990322834635178811996634902207295643594722680595657500945321243636623815039249616420559939782747977198187363687091368632601692436987687387195866827028280387118831378864675973306236404686260948905883451484580098548311247074893159558307834410195817431818988068645005780510046286783043158557643162146988748942058499854121663834118097581418648856423691,
  900708166012995256601978470212444739620733201302698512920882907227328707260511612487403901447865281336483601336079696388593581070211945632893738878014431611722081714020779416618302219839951207243823082018109478040089661640242979098308443785932808740226321109939663879502569270915037946913896724666414236984421499150108156762199925110553646290901059191216978978026966637458160627054936120277439374471714605050090534,
  1017952627805938735491052515757185200395107243434441297372330671663235274151839833224659261912111636558064322888398939149693023756759778115045446910889606686480162206606701378298415649265187441265021285689340842878304870651718247582593100312761461721261212825290289052175744749776527110724785256244214476686934349858105941801583940692356315421798039052126921684070044485128014124831326918465802141454335126205740153,
  1008184463020128393442139230562921867243503640427315380212560208123306011481689776624586731562834195448452061815978721579870874265695849755820550040811929185595424205767478128653335502196014556901614438736070188791333869891767106289636173876981619846408933103852619516923663012675007723947139546591962112942105297590322988669708128756937910900706860857147040791511535279869201531655580979984361616403804918577309069,
  392846727452547711768026162132561959749285174160268669246414035244701089737489218660081112416206840750383264280278113896340125458424628526940176516110953711401152632022838707938984187702755462430448932775511611293512362283467627071495557252448273778713105623426403108851240727523453729383911501679438323723440607202139944059087211946544321099157517565075536066677064614769464714826003253927461906219370406976039741,
  890113401427454432443684840373520470105921905387939330323394427512616215127471168810103077219842421265654910431988421093566187802299923946447799738046791495246876975008659493305970385272700798091490985138455750106789778328326889464375355192739778964979486822949553007482763159025939381035767012913592398473061311153674388833859893908341738206752926743480248174209681606164172699785059532072157720535363419979282054,
  911220972782830544670197238054689596389201023809402721198705815550760835313826440985976738725686385635029240966618417964104865248092139066794220976458847120345345917064308108423282213278761245291403367305806739119634134520260502529523517671746140900069914216630410872695646222927943965116739219445144668885355641949425041084702069211142163612055125392730554509216978496617805239271667495678902924977475441652731144,
  23228861616409470139281991072157787058961660896739139048968869846032672624983561013643087801061143887615913019113822255195920798989347197735056033604334328302718063548590276440007200519526775623705774204267318519842480143893544953885]

private def model_packet0 : ClippedChartReplay 64 137 20 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(2489749240377/2500000000000:ℚ),(6407415943/156250000000:ℚ),(-8058429/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(149203549/156250000000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(2489749240377/2500000000000:ℚ),(12823955267/625000000000:ℚ),(12789591647/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996078858181/10000000000000:ℚ),(282372251/39062500000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249804076297/250000000000:ℚ),(564673791/78125000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9920374472703/10000000000000:ℚ),(12849059101/312500000000:ℚ),(12789591647/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996078858181/10000000000000:ℚ),(282372251/39062500000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(9882468739893/10000000000000:ℚ),(6407415943/156250000000:ℚ),(25493290347/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2489749240377/2500000000000:ℚ),(12823955267/625000000000:ℚ),(12789591647/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9882468739893/10000000000000:ℚ),(4791670309/78125000000:ℚ),(12789591647/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979439401707/10000000000000:ℚ),(12837684253/625000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4970388027591/5000000000000:ℚ),(6431366607/156250000000:ℚ),(5095556137/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(7162721591/125000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(-14149009067/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(11151516699/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(11151516699/2000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 137 20 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269664602592403912446517653820736177164421643877803144951495623557303029931675618720401416035790045496555183820423349393772173007513687717307050944135689939162695977054863023870097662604282468318991731011316582072000283404956775164981421598355585 (-376589245928614357/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269017075878335765972141683142578341023437717426848906124734533058895434221691198248910999616947117770916607236177643480533830075278617852895309540230467014429569550756973312826564756520126461220282102751603655434544514844578669237806680317358209 (-1882573280453508009/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3246773908123749300263344589405553160104859198101748950631291507863985200676534580044482414588953650375929051534016720529922120943342499047991439831767537471255856765712187352551404844446797829945622662219478483539352514551208571496104568613220481 (-1869763853587340057/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3268296956366515997048984960794317421418303894942678844354926671132550811079323336522181242574284358339090057421516024053954041002237258584825604976741501861054079315477504081999001993276397317813306713352893386479833863625824536881671924258091136 (-1882158591664970413/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269226232737304724781313868941440740329483944788515924111423691565638127693173116625167017381462083342018450882000072720724910978270906363916276395783411702256554055548539137639223107737055035110888705533955933232272912418236737868168943982510341 (-470673436942832451/125000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269783246364832424255501485711003093690918924003849544706531257825813639454279825828798071184304927947091532331600583694095995585753860941379525036004246821692772849545746324970300873848726618133870202729000223886713228919274642319803770130563335 (-1883014573534173757/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269516291365134791656252192983738885758302027784416717009045422245190966911623664273509829150189668516882055500803646735273028872390462375283562111910129932107132380845687545244774778634202294414866812280970736116555103609314272949882013211328775 (-58839399606038521/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268734857376850627984325431739244954550163435185198688987309422048329443346136490202192839236499154044725954497764043359076203646842281700790143215788275624789587103120381659459658317757229447149684185959013093091133225072863658932068394219192448 (-188241076779210651/50000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3268252364019996426910359750222403065202511867398084378976176508972098352707909962278664204207668903644604399399900852220428187544431508609512846954079975682456155880864624069623570834945604243903523646604009822357375302079319887317778457181442178 (-1882132906754009343/500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269326018531415534065362240596255810038961361622719017035966693949580426348063018348431170683582204457139626615052525395991173782346275128458380633879151177193378207220987348666353343473386713974482529297898952061395630095265407754394916335341696 (-1882751248751640411/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269733106021929370348945945929627789432106154160897805623683115789423450124746464193919411042024719851792823825642103362635973922667109994741127947355055760194092525955813506304570892726148327981132718305791244196955792988581743421711236395335949 (-1882985668579482331/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267206501584358429197424792343564975332941958389033405927793314979276972296681322798584663917039370817820244520187078355232083873160037741243710392235679227759092064901568605926692937209100055446443317868674194784011467871500117716757358437367936 (-940765295936228127/250000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3268430160373585421327220300289257372406369141615128939919450408947560466509877395113675576096541041217828107258156630606416092436849175965009127967837341822896043736947313024247674170820200844234847661823284314576009495412772043211426831645327488 (-470558824764174333/125000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269878239523569978442138662927549950513789642005312585846764563084425348988130335984692957000428017692776975079041122992368268078502859091355174556571856819552569757845486829932607446625799306982783693317128773367195437409649280283609781908701453 (-1883069237337529433/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267201604761259030055231696451067604369731309609474871591375289028371102410322274055895465118088411523634644761917505683482053960061342420072294911776512400890143457520493516495186892458069239752166574237253361003551852773728150668909740191285517 (-470381944666503661/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268533983442060292646522948654839802807773829713655994234564031405234010964818031967226500045603329938456822222851886804333815242252068565132455029091082348537611881759095888538790207667082317650259524518363323096449778134379740130045173740503310 (-941147529052271067/250000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269404784451903901874150098968514985579743433196959682990326822210850775311818617488295082699378579619416734372971825475371168656757652199748023321603947413307417830388604969609628415776555099528177597884248581309802381691857988319387197887455360 (-470699136689018479/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269837241653579840115388841995391761271535399125862111931133747112619388325544127002479954980546676069634356409906290517752689011445058174505279744507888549900663342626283501277347094402375892793439539711119620052765724824746635565243298456961293 (-941522798377973067/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268343736655272068367178014772216753417137047896913301069207659285082390545293858153897775415483400169396096956135084880482635648689069208239042023304629050729205176067560211738029353217688168101152235434167545759033537061960997939826840565137539 (-1882185540649148991/500000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3256605739123442366532042700769988819541655320386170791984182265606794770699078540971378196887718975220174422321766718668662375067989490212195907381839064466894811931435180071390430207165720234047853315810708902146484643642838533428988086251090051 (-2930352784435100859/781250000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269122279434173288570842380380019363472695906180870092672115300738989730713177403729625816045290181546585508552998960882660910441452606437356601267679948060473710361722281574437893097597130393013486985569719589043593840438160214477259014412337427 (-14708077070484517/3906250000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤137) (j : Fin n) :
    Fin 137 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough137 : ∀ j : Fin 9,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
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

private def packedTree0_packet0 : ClippedChartTree 137 20 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269664602592403912446517653820736177164421643877803144951495623557303029931675618720401416035790045496555183820423349393772173007513687717307050944135689939162695977054863023870097662604282468318991731011316582072000283404956775164981421598355585 (-376589245928614357/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269017075878335765972141683142578341023437717426848906124734533058895434221691198248910999616947117770916607236177643480533830075278617852895309540230467014429569550756973312826564756520126461220282102751603655434544514844578669237806680317358209 (-1882573280453508009/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3246773908123749300263344589405553160104859198101748950631291507863985200676534580044482414588953650375929051534016720529922120943342499047991439831767537471255856765712187352551404844446797829945622662219478483539352514551208571496104568613220481 (-1869763853587340057/500000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 137 20 4 :=
  .leaf (decodeClippedLeaf 16 3268296956366515997048984960794317421418303894942678844354926671132550811079323336522181242574284358339090057421516024053954041002237258584825604976741501861054079315477504081999001993276397317813306713352893386479833863625824536881671924258091136 (-1882158591664970413/500000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 137 20 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3269226232737304724781313868941440740329483944788515924111423691565638127693173116625167017381462083342018450882000072720724910978270906363916276395783411702256554055548539137639223107737055035110888705533955933232272912418236737868168943982510341 (-470673436942832451/125000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269783246364832424255501485711003093690918924003849544706531257825813639454279825828798071184304927947091532331600583694095995585753860941379525036004246821692772849545746324970300873848726618133870202729000223886713228919274642319803770130563335 (-1883014573534173757/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269516291365134791656252192983738885758302027784416717009045422245190966911623664273509829150189668516882055500803646735273028872390462375283562111910129932107132380845687545244774778634202294414866812280970736116555103609314272949882013211328775 (-58839399606038521/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268734857376850627984325431739244954550163435185198688987309422048329443346136490202192839236499154044725954497764043359076203646842281700790143215788275624789587103120381659459658317757229447149684185959013093091133225072863658932068394219192448 (-188241076779210651/50000000000000000:ℚ) true)))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 137 20 4 :=
  .leaf (decodeClippedLeaf 16 3268252364019996426910359750222403065202511867398084378976176508972098352707909962278664204207668903644604399399900852220428187544431508609512846954079975682456155880864624069623570834945604243903523646604009822357375302079319887317778457181442178 (-1882132906754009343/500000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 137 20 4 :=
  .split 0 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 137 20 4 :=
  .split 0 true packedTree1_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 137 20 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3269326018531415534065362240596255810038961361622719017035966693949580426348063018348431170683582204457139626615052525395991173782346275128458380633879151177193378207220987348666353343473386713974482529297898952061395630095265407754394916335341696 (-1882751248751640411/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269733106021929370348945945929627789432106154160897805623683115789423450124746464193919411042024719851792823825642103362635973922667109994741127947355055760194092525955813506304570892726148327981132718305791244196955792988581743421711236395335949 (-1882985668579482331/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267206501584358429197424792343564975332941958389033405927793314979276972296681322798584663917039370817820244520187078355232083873160037741243710392235679227759092064901568605926692937209100055446443317868674194784011467871500117716757358437367936 (-940765295936228127/250000000000000000:ℚ) true)))

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 137 20 4 :=
  .split 1 false packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 137 20 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3268430160373585421327220300289257372406369141615128939919450408947560466509877395113675576096541041217828107258156630606416092436849175965009127967837341822896043736947313024247674170820200844234847661823284314576009495412772043211426831645327488 (-470558824764174333/125000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269878239523569978442138662927549950513789642005312585846764563084425348988130335984692957000428017692776975079041122992368268078502859091355174556571856819552569757845486829932607446625799306982783693317128773367195437409649280283609781908701453 (-1883069237337529433/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267201604761259030055231696451067604369731309609474871591375289028371102410322274055895465118088411523634644761917505683482053960061342420072294911776512400890143457520493516495186892458069239752166574237253361003551852773728150668909740191285517 (-470381944666503661/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268533983442060292646522948654839802807773829713655994234564031405234010964818031967226500045603329938456822222851886804333815242252068565132455029091082348537611881759095888538790207667082317650259524518363323096449778134379740130045173740503310 (-941147529052271067/250000000000000000:ℚ) true)))

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 137 20 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3269404784451903901874150098968514985579743433196959682990326822210850775311818617488295082699378579619416734372971825475371168656757652199748023321603947413307417830388604969609628415776555099528177597884248581309802381691857988319387197887455360 (-470699136689018479/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269837241653579840115388841995391761271535399125862111931133747112619388325544127002479954980546676069634356409906290517752689011445058174505279744507888549900663342626283501277347094402375892793439539711119620052765724824746635565243298456961293 (-941522798377973067/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268343736655272068367178014772216753417137047896913301069207659285082390545293858153897775415483400169396096956135084880482635648689069208239042023304629050729205176067560211738029353217688168101152235434167545759033537061960997939826840565137539 (-1882185540649148991/500000000000000000:ℚ) true)))

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 137 20 4 :=
  .split 1 false packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 137 20 4 :=
  .split 2 false packedTree7_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 137 20 4 :=
  .leaf (decodeClippedLeaf 16 3256605739123442366532042700769988819541655320386170791984182265606794770699078540971378196887718975220174422321766718668662375067989490212195907381839064466894811931435180071390430207165720234047853315810708902146484643642838533428988086251090051 (-2930352784435100859/781250000000000000:ℚ) true)

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 137 20 4 :=
  .split 1 true packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 137 20 4 :=
  .split 0 false packedTree0_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 137 20 4 :=
  .leaf (decodeClippedLeaf 16 3269122279434173288570842380380019363472695906180870092672115300738989730713177403729625816045290181546585508552998960882660910441452606437356601267679948060473710361722281574437893097597130393013486985569719589043593840438160214477259014412337427 (-14708077070484517/3906250000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 137 20 4 :=
  .split 2 true packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree16_packet0 from rfl]
  exact packedTree16OK_packet0

private theorem numeric310Positive0BoxG11S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Positive0BoxG11S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 1 2+(2419/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  apply numeric310Positive0BoxG11S0Grouped4Support16 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private theorem supportGridValid310SharedP63D20N128 : supportGrid310SharedP63D20N128.Valid (63/43:ℚ) (63/43:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[907117169195286137709059505070123276163598986706116880609879040313961869217408058174392205572121516166001573341097933377019712967121117971357330876151367894791127872194890557479002314441656826397206478519981648675668273120832785737254170117000055220434013480375829116534234890150943182169025171088002925203026900254496385822058080641684226268994590579660824585619843096158121568725033095364222469586964775882145036,
  386427328820643192962719023373580466846260243860954621358744670532871721413760914358054878345804636239061354959501990843284900426278401520740086357070467328174745977247855059963884637670877290311433574449062270954637018788010965957910546861528137861158787021216241826015085478405681999288246705535653928999281461777892053010679913807040885793767039365927333425133806824634635404789801201371464252658026132087640658,
  937449281230075524670547810814964493686738788277744894172664147895525265190203420124820090555259805667687952122560496644344858436140207345465901363649101335254730235633350025116321476100456986128697287891467910374517046624482655127861467017086820551326346659262705201796584332170490698737505137785098533209242894018441458292598427017308628043686565314814819041537406502800727414628992627665029820314513603780537823,
  1007650834557602513534598971656788196984632738579704965298510110719052546332845184341753066471021599965693095337791909106029725046933291999814844981663125306727916039303567734679544142690243907268407123356072866509960755111149226206124228713330375058325057656793381044038742306714160935971322623551076733863600453265015655521677870095910963038515912995373752288637962786689569543142089348081778569093334052196132258,
  392440735487832312151204953930281934461062761212575492718835509057983912915760557313211239391860494889566651343410904890644718145945617876137362552452818516809357157448368563226094322155398150618504763470530642945583022998254076150686191194550925136258731436482985876272313790240605323347389590668594709116842726151592686976574596539825108546801066046213816870637895098339722129107010251650758530798596137223965493,
  395700116245995280056152363010698802733716790343650692409860184513067873473529003521519409952722718356622651971590912889389542580987702801047513159437256427080235784034708908155965947982471768807907533001344114166679553872044151121039383336986544949129039850731355090552282412735074197247471670759513832594578763941028766772641006809634220952686981783340300283291869656431533665385137000207884218561178699589891900,
  411022871718325887149278493293845240974320002000127144973038162787938021819876365781445486292536189108168275604851348327819654443463967439580894040027735111499668078580008308559699891964782529898314691551901758668720818649569865692169952437725292789167478668127223332246938651258005484063836762724793659518147917744365666604570685294401829970067246171804143924395485780439967886853741271489163965099742503434811265,
  55453000129103419245296968652323405488605357329322815553674027078480184353186692159462242566997434139108679243306744389747550222502036385979227255885081313870922037485895662886989105950061354516919903471533827863718059961177420788673]

private def model_packet1 : ClippedChartReplay 128 121 19 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9960689719963/10000000000000:ℚ),(12250680643/625000000000:ℚ),(305473521/15625000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(552394751/625000000000:ℚ),(1726031/1953125000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996287846431/10000000000000:ℚ),(4264548321/625000000000:ℚ),(1726031/1953125000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998516097283/2000000000000:ℚ),(2132024097/312500000000:ℚ),(4260190063/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(2508524646103/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9886346721097/10000000000000:ℚ),(7406336053/125000000000:ℚ),(305473521/15625000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960689719963/10000000000000:ℚ),(12250680643/625000000000:ℚ),(305473521/15625000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1996058116197/2000000000000:ℚ),(3065795261/156250000000:ℚ),(551829793/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9976585089641/10000000000000:ℚ),(12261746581/625000000000:ℚ),(4260190063/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996058116197/2000000000000:ℚ),(3065795261/156250000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9942745400073/10000000000000:ℚ),(6194560337/156250000000:ℚ),(959903891/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(17227055683/312500000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18501904831/625000000000:ℚ),(-13687423367/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 121 19 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313850434654264543868042149146159811786947947809612905626077300331179798846886816603359226981380262664112395825637166361043534123383256517234575012260576816941307941783361679238983753398298476363109892484368148319839258553288234725516165456953473 (-369750968945425190619/96875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313245416532206066348892100744474956967838408249884845399310877742315660952756822626491728901657912793273345652418952858781107830686291894315934533963447542231503996659900037006342470762621155802011419991544378724486247732018139431947259578826881 (-1478733824618255193723/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291148085546407686595400246219610594367472083008734454939286125749956661961695945379823988641477920185670977044684967469511380159697078416827231987479181462158294455626019076391289389687734274758290306482834395048403037110336248342831099301118081 (-14688716265491630469171/3875000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3312432960648650354627122291591487291565174146286963783951426792450992394261237206267458062265829917593602747406607361034986087108223351536164833612574921081361295080586430653493688727608379756044020206381109759913486794467224419142565020458221696 (-59134849640834300500503/15500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313804878571283646757150919338822484455012278258026787529766287498645452876231241236693105509022459649391782209208860637029676459746685909698967604537413287120640275842414537783403739326850442740198055125789887543454756657443236626219266904445189 (-59159341087936450401147/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314201781711628098391247725207512791353981395407252087321649278986131952052745111978190212534780355532542156120048291189757682484243840151631207433810839933745179022882362435015842850202679498389268917805892397103980008842282282282811437137547525 (-14791606584899326888503/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313999813805720385694597792090965774471876322155460852225316326975095971161224804659878249786941426654730409812723874695674752915232187672144555072083412459812887976480066757001105231748292920672464312363411820056547400788671092621429836645683461 (-11832564185348071930831/3100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3312852133915323178609998507735231296229068331126749096372679850094522875859568370566544401394561706064732369045421138954393518304085092667010996540614710688530669824847111278776657232287529008056890624409075227208257214714182246338803588253802626 (-11828466853775408027487/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312991120341158700147442831946436750256902674233514185812072705255092491692520035569538574116278706868260686895983176124737061284855919601017292828772483164490190754083462134625171304973702394621065658208864904706541643613929781079159078964117635 (-295724072668540940199/77500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3311301716371953460287366203980616445621398675236824661028828709165355215564783875177587083324991850521813114192143577800150163629752463799681560353136043045593008390473401838331437435673440422640057622925284133905546944849458394345925729124642947 (-92366646813295533489/24218750000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314238690213391901052672662490060975401895718752200042456839349862873404615492947470352051693525757150275295357052438999001421609808089047875395286675975543405424794679142858813721834606943109969790486574794127182582030121327815921753227717529867 (-59167086200447546063209/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312226408482819269422669540240761083659345254012707116148611206258849381179995841885822281245918599766890796941500749727456482744211504270198827932106431931791866606167660381750423817430132137914063124235670227958917358600118886478456016286670976 (-59131161538159909779789/15500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3311534445703819264962401463347646161991590712232049164887774601975790531495149511602019903736259306831173436246618789722478647954625294588899911289805188035433436103983944938237600336144302360560926360280648987660530488810787960969381838257815683 (-29559404322010039800957/7750000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314178365520319121069618684229457619752648747340782907247862922401746417872461131201083351054221063453317206819366776722022637160575912414116633597237080937714888785441270208691445938661837285497422045246090861626090228750187314411944661198852357 (-3697875595209727346301/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313876637867231586613298046819262026637087843369994906127594547469171563038620119410551642068588479642593228574480399859530560111545753103731842800978085739600648414875063328252052094959055179798432602455514226940137170840367721234061188485632261 (-11832124456871424712421/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312557673356090035988014192843346453181563462700670309326274233147386449798273521689161802669370986110154941753346064747726883523777539675460195612204459846930533035313649338058099738543979277100366088104229417679523768885572394424115237950640258 (-59137076373121600118839/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311869513429071595741748735341236994191087998635390703566703725815799518095507113024263109092890870131167288412929665417449220728736069820361450072083123459687704152135550720801864035235671375761083858635011022502723542800545516006266627653390603 (-923824847352016465401/242187500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311863574728717720616006282296745253995804585426282620997880459528095250171209166969952257893892861668936323894393687123612038902927549360331036854249458192908702311693425007402752729397555091618434089596468539685457470564405019833677949552783488 (-59124685740772394411623/15500000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3310656351553189928453972156612027251844301355613967915204478304124443119494879315059269801155641144953710365000298347440988355241668610603536325215547018568216757592678846989555951627561195913851719819589990156652407351562154432025175513788661888 (-461743229119440081129/121093750000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314232022198958888336863368528902200466308138358608612808041901915054455404354863252750025654313841683914963296884564583568015863508472089911587799158011518334723577824399473186777444136766110997776439516193355654611491644428917807105481795719435 (-11833393211065105123119/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312399360107171762211788488583319362641247122031638854473355022389677509300786628536012186487392511443441572895174151629523736979457938633960090290034635165491164077484174517799226513997007691284241554074707994927059893344493296360922442986180875 (-3695890615977225975801/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313793756531585436037492207311074834126691580339605733158880601816415192286143859536982157360041875872465073894085335306757219449393243249721885562099073253966884744623790101101828222470151648383163047883821387127110576563008867251226799981879427 (-59159142260961588878277/15500000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3300665738459813901318325607812534466626789756371342065050978715740047490720898400123558553955188941371386501461652014728536657780041358008871587491747922471098380251060851166462575770443261837569432265052448838752288463307032268268035876397273360 (-58924777384515480752427/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313810739130844076598533385628097623582109972813476189452526920000953040440434477381030181585748925699309665100097834711031142132636166912453380393600532260398351636395897331591704308153732130827739190565141841036105259845318423876391310144852242 (-59159445299153066084209/15500000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤121) (j : Fin n) :
    Fin 121 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough121 : ∀ j : Fin 57,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h121 : j.val<121
  · let offset : Fin 57 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough121 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 121 19 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313850434654264543868042149146159811786947947809612905626077300331179798846886816603359226981380262664112395825637166361043534123383256517234575012260576816941307941783361679238983753398298476363109892484368148319839258553288234725516165456953473 (-369750968945425190619/96875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313245416532206066348892100744474956967838408249884845399310877742315660952756822626491728901657912793273345652418952858781107830686291894315934533963447542231503996659900037006342470762621155802011419991544378724486247732018139431947259578826881 (-1478733824618255193723/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291148085546407686595400246219610594367472083008734454939286125749956661961695945379823988641477920185670977044684967469511380159697078416827231987479181462158294455626019076391289389687734274758290306482834395048403037110336248342831099301118081 (-14688716265491630469171/3875000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 121 19 4 :=
  .leaf (decodeClippedLeaf 16 3312432960648650354627122291591487291565174146286963783951426792450992394261237206267458062265829917593602747406607361034986087108223351536164833612574921081361295080586430653493688727608379756044020206381109759913486794467224419142565020458221696 (-59134849640834300500503/15500000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 121 19 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313804878571283646757150919338822484455012278258026787529766287498645452876231241236693105509022459649391782209208860637029676459746685909698967604537413287120640275842414537783403739326850442740198055125789887543454756657443236626219266904445189 (-59159341087936450401147/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314201781711628098391247725207512791353981395407252087321649278986131952052745111978190212534780355532542156120048291189757682484243840151631207433810839933745179022882362435015842850202679498389268917805892397103980008842282282282811437137547525 (-14791606584899326888503/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313999813805720385694597792090965774471876322155460852225316326975095971161224804659878249786941426654730409812723874695674752915232187672144555072083412459812887976480066757001105231748292920672464312363411820056547400788671092621429836645683461 (-11832564185348071930831/3100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3312852133915323178609998507735231296229068331126749096372679850094522875859568370566544401394561706064732369045421138954393518304085092667010996540614710688530669824847111278776657232287529008056890624409075227208257214714182246338803588253802626 (-11828466853775408027487/3100000000000000000000:ℚ) true))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 121 19 4 :=
  .leaf (decodeClippedLeaf 16 3312991120341158700147442831946436750256902674233514185812072705255092491692520035569538574116278706868260686895983176124737061284855919601017292828772483164490190754083462134625171304973702394621065658208864904706541643613929781079159078964117635 (-295724072668540940199/77500000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 121 19 4 :=
  .split 0 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 121 19 4 :=
  .split 0 true packedTree1_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 121 19 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3311301716371953460287366203980616445621398675236824661028828709165355215564783875177587083324991850521813114192143577800150163629752463799681560353136043045593008390473401838331437435673440422640057622925284133905546944849458394345925729124642947 (-92366646813295533489/24218750000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314238690213391901052672662490060975401895718752200042456839349862873404615492947470352051693525757150275295357052438999001421609808089047875395286675975543405424794679142858813721834606943109969790486574794127182582030121327815921753227717529867 (-59167086200447546063209/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312226408482819269422669540240761083659345254012707116148611206258849381179995841885822281245918599766890796941500749727456482744211504270198827932106431931791866606167660381750423817430132137914063124235670227958917358600118886478456016286670976 (-59131161538159909779789/15500000000000000000000:ℚ) true)))

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 121 19 4 :=
  .split 1 false packedTree5_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 121 19 4 :=
  .leaf (decodeClippedLeaf 16 3311534445703819264962401463347646161991590712232049164887774601975790531495149511602019903736259306831173436246618789722478647954625294588899911289805188035433436103983944938237600336144302360560926360280648987660530488810787960969381838257815683 (-29559404322010039800957/7750000000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 121 19 4 :=
  .split 2 false
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314178365520319121069618684229457619752648747340782907247862922401746417872461131201083351054221063453317206819366776722022637160575912414116633597237080937714888785441270208691445938661837285497422045246090861626090228750187314411944661198852357 (-3697875595209727346301/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313876637867231586613298046819262026637087843369994906127594547469171563038620119410551642068588479642593228574480399859530560111545753103731842800978085739600648414875063328252052094959055179798432602455514226940137170840367721234061188485632261 (-11832124456871424712421/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312557673356090035988014192843346453181563462700670309326274233147386449798273521689161802669370986110154941753346064747726883523777539675460195612204459846930533035313649338058099738543979277100366088104229417679523768885572394424115237950640258 (-59137076373121600118839/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311869513429071595741748735341236994191087998635390703566703725815799518095507113024263109092890870131167288412929665417449220728736069820361450072083123459687704152135550720801864035235671375761083858635011022502723542800545516006266627653390603 (-923824847352016465401/242187500000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 121 19 4 :=
  .leaf (decodeClippedLeaf 16 3311863574728717720616006282296745253995804585426282620997880459528095250171209166969952257893892861668936323894393687123612038902927549360331036854249458192908702311693425007402752729397555091618434089596468539685457470564405019833677949552783488 (-59124685740772394411623/15500000000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 121 19 4 :=
  .split 0 false packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 121 19 4 :=
  .split 0 true packedTree8_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 121 19 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3310656351553189928453972156612027251844301355613967915204478304124443119494879315059269801155641144953710365000298347440988355241668610603536325215547018568216757592678846989555951627561195913851719819589990156652407351562154432025175513788661888 (-461743229119440081129/121093750000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314232022198958888336863368528902200466308138358608612808041901915054455404354863252750025654313841683914963296884564583568015863508472089911587799158011518334723577824399473186777444136766110997776439516193355654611491644428917807105481795719435 (-11833393211065105123119/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312399360107171762211788488583319362641247122031638854473355022389677509300786628536012186487392511443441572895174151629523736979457938633960090290034635165491164077484174517799226513997007691284241554074707994927059893344493296360922442986180875 (-3695890615977225975801/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313793756531585436037492207311074834126691580339605733158880601816415192286143859536982157360041875872465073894085335306757219449393243249721885562099073253966884744623790101101828222470151648383163047883821387127110576563008867251226799981879427 (-59159142260961588878277/15500000000000000000000:ℚ) true)))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 121 19 4 :=
  .split 1 false packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 121 19 4 :=
  .split 2 false packedTree7_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 121 19 4 :=
  .leaf (decodeClippedLeaf 16 3300665738459813901318325607812534466626789756371342065050978715740047490720898400123558553955188941371386501461652014728536657780041358008871587491747922471098380251060851166462575770443261837569432265052448838752288463307032268268035876397273360 (-58924777384515480752427/15500000000000000000000:ℚ) true)

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 121 19 4 :=
  .split 1 true packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet0 : ClippedChartTree 121 19 4 :=
  .split 0 false packedTree0_packet1 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 121 19 4 :=
  .leaf (decodeClippedLeaf 16 3313810739130844076598533385628097623582109972813476189452526920000953040440434477381030181585748925699309665100097834711031142132636166912453380393600532260398351636395897331591704308153732130827739190565141841036105259845318423876391310144852242 (-59159445299153066084209/15500000000000000000000:ℚ) true)

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 121 19 4 :=
  .split 2 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree20_packet0 from rfl]
  exact packedTree20OK_packet0

private theorem numeric310Positive0BoxG11S1Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (25/8:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Positive0BoxG11S1Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 1 2+(2419/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  apply numeric310Positive0BoxG11S1Grouped4Support16 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private theorem supportGridValid310SharedP127D40N64 : supportGrid310SharedP127D40N64.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[354844390641203320546038842954301757256463821536263880341606994510513357703973535005936948378999967698396454150233947719614240415547293937396111950333229826593696274832436038601439304710560748406465044829191352666216468395533728618788956889617218285737096680596164773231530511728875245466476678929668773682927960907246586206825924191238014367588157077757744018106787088945453085688276256100912127947442391565304127,
  388150339825403996946165141666074552404753551002341873688412267787572817104017214328449694955557533914707018469257984223422974420816289581002501067107554946036617022721519328648622775081781023307106341724163456564512508569006052812372650579296558965906840497242311792885005937800717646130381645940929017851046798557578991501921881526196771364531246542923072237342923042006744953145093566191722344996193538515648145,
  1013136117557973640842114538167165713528050353787694202693202797054491906172012558101282388603078697382203170330321736443993077156026170142160343134473804320021313440003598072012051459677864574690472291589713219150908493974487210660854601471815929199801916417280368206636239655968221030382784680070078071122622810468173993085231689571390418576954748798874202793824379840754059483542819131025417346659063163517162006,
  1037676956548659682873025803067376450938411822298414689765761925071235856316243471913654681010289887733829082019482261948783193118029062665794896688240951276175372896491384400833773713745361980216829965010157485017173016203267983041808221600740445380341608507296750574740871599209883443750013478598089537082898611169353070300750005765003567389713006018755720731710195543589011259099076353316652569191284674759444994,
  940067333404552314573728263124568359870200253533553710255481898801714112432272491078386154920091587022457361413446728526271648489022617322550083513801270110389350244735364243042655391668281404792513862600486493062508828287274885880266427408096258702158169843067243144357695216621130571309336137671458417029822982159569581549144350769183769146295602266401956718861218803955690181298496925035055808300123627811361819,
  939130858708612460876544082593091112231260757368889337589586756197538259161154478533304913354861706267773933910335532061285880889471379138850636249750571360370691174447256277884284471661775428307267508358249723115265893445455745925279937590114854679581607313473999383016279241831794643614669884698594752821818281905917547978315864743528580006209062243095882608961201378628170953674760227192093954281062804826705939,
  1016427255404362844241524499151402732067207840474702998143285148140897123136681966106343674041120577883391168294956282653979933925075470601031976699105731034416808945157965790702503686774406376543892675528866429345630520324264391306397739142250828689379270444224424266595032811450318023513958366622795825546924196765579181706736549399513057433734551505747034634704488262110928184245315956395579155514751306368506947,
  951829633204814984050973943321430911302050231746345827442537978386521218045467705444186383750404345146008398556208799245249871389816202075991487454588829018587401681140226451602605797242799787116976926495024396701730083975596699052627037202584797688956721600619892136161742638850081884593724580083652633378568971106006885467839546706234790135656635669781472234689785740531528889092185365068943590812790571856838027,
  390777140758692107950520575346033182430438818216496526280810048294465092345740786183296821560792086063404995923838582310459319223451111680438718188413158503228892311571453022143083821035504766800251326796370005992814848421568155324945555657338461211836215597878684055233848556728832530365096599961159035355612026601380510494100539097804560630147383832047189962468624784314985104138664104038733339170071253345280250,
  896055859963023263532115847617391654998325811773261571538191500186345828401166560000236162529802615973629334064908944450617917232591335777676476128378242578755104663222587574837045789880480140383403119276085298500305353534443866011612061831985076909098442947373840486807144532020961569631302382109533267897802356314056253144052617881702879623453422582180401360463715559065372479635072676351088619364463712403328671,
  932938441381335892857874280196814083697468250222654032743835523763941383000729276381140370829502949459645244561852069974980202209198475405731458488382646587932854263487204233069330751960136130782733419133553345739795612446217048656613850162080643654473416140171698663491340299589888068174586294280617767708259032890993808118312451796262432031630171187159692261551824508372873865016036443425040321575073766528232847,
  1011745213582474948352988767443888447666005035703308515402009076230879487569398255352584388847098768681716583768082066456836346101782705063744836138937253998476019699196688385539807408396115320675660602111170582450287935987423109337700423993645532692301933392047110434378533530510220872818309528811705024513856102392848790369961838641483928745677912781095144290020205343962661374345934756342273166164630919263358248,
  393314998465152318599110189864895412311796927128932470314984540152560497537632660196834849729179051175502787786047136256001677087692721963518914653346954661245813877750388319532327968430372648877363065240455272472372499659164553279908216450910548217323173698710168644718870043162920048313532453756627562038519149807298239481159051020128410197917417663487012531484725482770265763515668833648859888834558211504571709,
  1012415239628579238949897341748268235911591083007504130496050618556332002949902483562726133347268936586791523692109012226130404955228055137757698546892541254848028727486272428703397747006284123708395556748565520429183117880545897471100492784155124321422775405881571173691383513392783829325261148306724243559664232874685415741847866029274570882003136779727041481185946103483192725214807586727101803780694899593413534,
  381460609731614792337560901698415545423186996524626671144534464483424218388848198066583324181810788933549067332898378282715560439299261350449595634055411915804369421837986861707856521500942729918334548984507801659648724966742933403519391841402232808953625301584944445202110292971358294021441849191400217891329632901117514045367595616280618021639096992590296050893999846782288895807724185614012112128231160285664412,
  8142892489784106182140395739423714094959126034420155335045397528739730064059690482066490317766125319312]

private def model_packet2 : ClippedChartReplay 64 244 26 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(-13238387371/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(996231546363/1000000000000:ℚ),(2925764263/156250000000:ℚ),(5836872459/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499121471169/2500000000000:ℚ),(4025429261/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4986077100427/5000000000000:ℚ),(2308322067/156250000000:ℚ),(922414509/62500000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4973778678897/5000000000000:ℚ),(4768006373/156250000000:ℚ),(922414509/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(2012493561/312500000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(2012493561/312500000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(501622293477/500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9890106448149/10000000000000:ℚ),(35772728879/625000000000:ℚ),(5836872459/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(127383027/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9965449653509/10000000000000:ℚ),(35576396509/1250000000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2494399935297/2500000000000:ℚ),(2342630883/125000000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(996231546363/1000000000000:ℚ),(2925764263/156250000000:ℚ),(5836872459/312500000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(311909741183/312500000000:ℚ),(2342630883/125000000000:ℚ),(127383027/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(28875737289/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(28875737289/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 244 26 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357607820741881631394419284346681493433318880635021070986100147399492326284671052677553309704084208153257694952552992910053817404463983671397025413086451754496884362885060697637936076417623827610047183447073595579778962713428691702809363019198593 (-10489732746547331526413/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356998009984449856692054955535704695030361146470663835253228227876558691959481450879870170069874854955618244810501541981148774253517776853383396075690032922837988219083041302096554880179161799858954873810196443380576597980833213743106506702504065 (-104878276697459758469699/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3323896475617614381813356505579917240778141227467908715373556243100983638947869048421667637725561281779760165182016632229511508571142931383635602166821479560783562474514515921078576308341816269929213498274817822205847586654284268194144157646573697 (-415376506234332124196251/108500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357618786499992171752983582634905950477569895005267921803765913792406892681236141175674654327775865819463314824937398247885577419507042342152126269206008609519515380142491792906812897137280383612140220348014580351426758576692817272504087790407808 (-839181334042795095049/217000000000000000000:ℚ) true))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357409681734885503320771705285348899549883764243997286278311548707571514367142208955016349578284897857718184698369156757299538196749797914569763322149760583833746462079561580428228734961140998527228194617039149052564787162392713370132485994004742 (-104891134830569617632461/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357755584983591519152880695149516117017797399229947675028170056965501042310872876228187782466670391147345534061711350919624424138018365320869950639634504459174192889970171289578616622386434136954553386915600927343010408917309902876771289594675462 (-104901942159817901755953/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357796061914953208507637619827193962059564939105683577837778937645662016624183980617884436144677913893654621475401650339528777918570303136753754804100066868291469131497166191895116725101842553651246214430718628624914669695275114233241169392124170 (-52451602640244180443981/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357660982528824556037461132826310889798608039277604564291915484188805214244025972389291481496639116764138768246864757908047875406480741071143104650405047305989690961884998142083765805092481521450906406415294363547179506398422791037951901878120576 (-5244949309496056624707/1356250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3354633443506984061690642265558603248623728987177814378730327576694423278304683299830853968117050607619961060021364540663523844477455490140087815044861656452029635971071496654072805407814303205922914553840153956511577363633941743194224943866134790 (-52402201649302983114813/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357860267600801305328451582212991531898121448937374992080191388140647779068729598604830491055749203996740828997828532335791350658158980439636970180532238181511401821247456455930445612287098905779330061655253455961309407624995280495894687438422278 (-52452606585767957827161/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3356112544552239981569099551586896727704634164102801199553062636367124944557434761285777204902853244223470456484544428926785821066809813611016444269324398824793470681098096880559876101981525536240229385378932681999516897594942148768701065762795650 (-13106326400107328728573/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355052538632862377600413898125270859945984864615590615190874582948522216908678068282808870526613938021878121851990123462591509765474780069367839126936029227173145188341964344792158550572051528818101679284615760735788844288022264669145026274246784 (-52408746886380089600109/13562500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3356726861428800050980299899926995387418463214100699183393574595874542888844335536880837282029498063076329329582873332625890190917012994400607117104707832913672651237356368790160705455941074467803898514211423380938587436804563773768944924050153600 (-104869801495876858612509/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357748526265187493099989861040672022668086512545653775312569225399853304905465547084050368446970790801253283047615934088412235762020335250188848216104844645454702769915107538869873243466324568535614673078462493735095351536962517693255887851176198 (-52450860909856517462383/13562500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357729954803115140870782478036475432022918769921509553572407715884139660288679625466436116800263899402104744082862919470460991473287812097761294125885301693090523613203073509352493280206757734440656694136640541834211910232077041326217837463101568 (-26225285581507817971163/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357546532312348347696660769033792971477094041134919632345647069383196684287945807553467206462650987276152216726165577570054082155954429267624281170002589241931243599041398149043924881276431249380325547208599087007522046919051237355600097670602880 (-13111926372781655778669/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357657283864569307914100981660871986737237731767038949638648648715856417694093756334970138205091543709283824371623420259140572376755185681339479437485447451171706341012483594585631890561530592767640430002555629334449093227807213371534487218110726 (-13112358924772168437511/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354317598417088496957739470535873059538570619246703821511413950641124152163055723607631458895406572080434272251582967319639588076742941728760902865415824452816189517147740083676938756220067193227302601160872396046994800398572178388547100653994246 (-26198633770249523810133/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357743004315735831275140810412478285230924101763429383810744044823865729284943736157045661677469704641230030782830229826094543103502911897728936018966123550066319998682808547183339774637625753166556202309511273193081124781558535748850991201861894 (-20980309958863736683929/5425000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3356908434587439010529187043614544348895479340380709283473604271276573903203535426810691927548456304363439874293917735409084306332858848633767770302413288337383715332224440884509409147606841479605971283549466187717971824659328370529211330742337666 (-104875476078140260157373/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355858691159025692998062648986138133777797894297713823868062427496104735995240777355967348187910694553598182173739356928182183077111836968550878801092202958018871307816277497948612888081501554708702683091284065717130989515804992973208579157921920 (-104842678858884750886237/27125000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357795254460081142980503426151047693319186714168233377424249284421014305733106031807603492350511869761236192951203968702872644435793908927843759752785950699157112168763092782237065943113221272499061150926753051407689715804168623558986768143192192 (-104903181088963170045743/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357829506174843050133489465448379320729003968663940490591981440815414616747194764998009895268320755862149012816828979463775321110399981927557194236768389539102402462085945487484090856351824479539975083049070191645211439953392989551123742260019462 (-104904249984711286051959/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357889205741563014825312723840098247236184058330070263496148758245617447950017412276932484622239564740334932092067774101404420260648091787604123107277002733637597068867573490048043593897304497779124308143770578465930345020625088810164416237514880 (-52453058308459447115681/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357832319243431928362080612053076283681586393403624785691897903116487439713435271156058240144098634797830643751775391149440011074549232790617146347823813255020954721312393732454789836409346850859857334443225419314640691724078642332999826729681163 (-52452171429285565307763/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3354269099030862091979805136709000141860154739985147773387131215992569952656482370646960218472093589596713852816661904767911147418204608784803110954862607594066519813271920481636225752452889110073857943865612085302579264373118406697341436415000838 (-52396509791033172329223/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357878213936520780478279734964126817203240316527172235242312046074176533599805868665362525929479719368254149920960650915993932571745170137536080829575533978515577460554749150678439958256037220389232562120765501936729467423605204525211914661609734 (-104905773785934044512899/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355535605022207603424700943793674222093087199102974281410133279327629742018381565458527716308072907153618945199258325394004789632114389256765887244949170409340735096968913469271064515813230781630330075131010197754626615437771931443625707833872514 (-13104073233156513455339/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356486891050010349967679153349206030861019362345228682955303318136409702032768721782948068986513604605176412088292421904817669196865433658951123712782205516370128534123787314132866704221066936630477847448177849527649663058905653797094345840869653 (-13107788377873520926107/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355294019733672600838276629839868728935199648296388046358123700657079936901745758327763945435665310284276422227721501914005400933666133026010771277796062545587805208279973784435454024567401062706123373490603807402775397965221488421212719851167872 (-104825039103085442153077/27125000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357765691192966575856197015910877609537328558116242281817875044005439873877715611987318888873546885928438674862106607650505679978749023032900122509815203088041316727876216619349679979365672763568347853309051431341667854289663493318761677245792384 (-4196090288144602728423/1085000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357746025759775166222028594046031643478250248446735065605943765881648008272976960492595000501783943922557242180491916110413144098559382240530419202892851396418506098232325176533221159203263148395638437426630470359290592650049034077964975911289098 (-52450822247298324906771/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357592557240093764456370331387562283438213853805110868060584541482528777869079920312024718563084317765880536776560414554485414420503347271603058771754992950968395252712623038759885008763600555193737059755247593379030967469721285128769841044152448 (-52448424787356049317321/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356484598920048978364314857665623294935991588838065477379852602007013996383413010087446188182468775502525806567623328951129063376031332326853987708561196798729096110226680925490061167935805616548936663128300684837643649103705953869698185208086790 (-20972447008262873074517/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353443255024577399354004345766026042840250027203466399879587533724635257042881699359608739889674062473706343720857438508461406247072417278921900860792630634323121574501834576930067479984223314912528600573079607565209773408057086080719778244558979 (-2619180446955303708441/678125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357727063593731730339215587067734769934494940809473258139860879486485905448348881430057048370959958419319546128856626715146173578591964660437962565354057909302542608618613772665317806528523914210071576752307188843334241633873729419737852207776006 (-104901051429889783982853/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356820239677791560580468518319133398076157956997951679740624984876020326446503957457665848455270144241460162750242769116220664250607067262411376229792206182686890027472419814304917695354947620222811194816567499161695449599994732209882776487063682 (-104872719459020050516981/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356768927222976574133494086809192065207392771726464915080149232363370470249929335098327552332008848966561634681605334998556263294673182129675228334695207508960994054372148703555176657731132683119079847226785774923729066160379580404509497362825493 (-1638611208671781372009/423828125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357901734315556084997750141575271839622695267414796609735438479919527392159544508311738524057500955861480705417966451165953893748512887072099500989420178545246446804610034016223084751065776180752494676620262696101036544610843642673214311166726275 (-10490650937526744315859/2712500000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3345206251586254538974336621033541452746465616541070457125433970870210178227366575727252540556634690077067636482875138729516106011516987065070072729169820701146536345728072883119928754515457395597185211183990649035805494322583887306191314065113368 (-104509880723912045485651/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357550621680574305389425095059242030417445983892845655215316962602452387963922105995757792762062577907875096505487417836964749357148720931200468615995407730709698951785061610285587729871830694345113251392875244548681505045043908299987195609301273 (-52447769337136878856047/13562500000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤244) (j : Fin n) :
    Fin 244 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough244 : ∀ j : Fin 52,((model_packet2.core.support (supportIndex_packet2 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h244 : j.val<244
  · let offset : Fin 52 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet2 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough244 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 244 26 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357607820741881631394419284346681493433318880635021070986100147399492326284671052677553309704084208153257694952552992910053817404463983671397025413086451754496884362885060697637936076417623827610047183447073595579778962713428691702809363019198593 (-10489732746547331526413/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356998009984449856692054955535704695030361146470663835253228227876558691959481450879870170069874854955618244810501541981148774253517776853383396075690032922837988219083041302096554880179161799858954873810196443380576597980833213743106506702504065 (-104878276697459758469699/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3323896475617614381813356505579917240778141227467908715373556243100983638947869048421667637725561281779760165182016632229511508571142931383635602166821479560783562474514515921078576308341816269929213498274817822205847586654284268194144157646573697 (-415376506234332124196251/108500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3357618786499992171752983582634905950477569895005267921803765913792406892681236141175674654327775865819463314824937398247885577419507042342152126269206008609519515380142491792906812897137280383612140220348014580351426758576692817272504087790407808 (-839181334042795095049/217000000000000000000:ℚ) true)

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3357409681734885503320771705285348899549883764243997286278311548707571514367142208955016349578284897857718184698369156757299538196749797914569763322149760583833746462079561580428228734961140998527228194617039149052564787162392713370132485994004742 (-104891134830569617632461/27125000000000000000000:ℚ) true)

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree3_packet2 : ClippedChartTree 244 26 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357755584983591519152880695149516117017797399229947675028170056965501042310872876228187782466670391147345534061711350919624424138018365320869950639634504459174192889970171289578616622386434136954553386915600927343010408917309902876771289594675462 (-104901942159817901755953/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357796061914953208507637619827193962059564939105683577837778937645662016624183980617884436144677913893654621475401650339528777918570303136753754804100066868291469131497166191895116725101842553651246214430718628624914669695275114233241169392124170 (-52451602640244180443981/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357660982528824556037461132826310889798608039277604564291915484188805214244025972389291481496639116764138768246864757908047875406480741071143104650405047305989690961884998142083765805092481521450906406415294363547179506398422791037951901878120576 (-5244949309496056624707/1356250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3354633443506984061690642265558603248623728987177814378730327576694423278304683299830853968117050607619961060021364540663523844477455490140087815044861656452029635971071496654072805407814303205922914553840153956511577363633941743194224943866134790 (-52402201649302983114813/13562500000000000000000:ℚ) true))

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3357860267600801305328451582212991531898121448937374992080191388140647779068729598604830491055749203996740828997828532335791350658158980439636970180532238181511401821247456455930445612287098905779330061655253455961309407624995280495894687438422278 (-52452606585767957827161/13562500000000000000000:ℚ) true)

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5_packet2 : ClippedChartTree 244 26 4 :=
  .split 2 true packedTree3_packet2 packedTree4_packet2

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet2,packedTree4OK_packet2⟩

private def packedTree6_packet2 : ClippedChartTree 244 26 4 :=
  .split 2 false packedTree2_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3356112544552239981569099551586896727704634164102801199553062636367124944557434761285777204902853244223470456484544428926785821066809813611016444269324398824793470681098096880559876101981525536240229385378932681999516897594942148768701065762795650 (-13106326400107328728573/3390625000000000000000:ℚ) true)

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 244 26 4 :=
  .split 0 true packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3355052538632862377600413898125270859945984864615590615190874582948522216908678068282808870526613938021878121851990123462591509765474780069367839126936029227173145188341964344792158550572051528818101679284615760735788844288022264669145026274246784 (-52408746886380089600109/13562500000000000000000:ℚ) true)

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10_packet2 : ClippedChartTree 244 26 4 :=
  .split 0 false packedTree8_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet2 : ClippedChartTree 244 26 4 :=
  .split 0 true packedTree1_packet2 packedTree10_packet2

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet2,packedTree10OK_packet2⟩

private def packedTree12_packet2 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3356726861428800050980299899926995387418463214100699183393574595874542888844335536880837282029498063076329329582873332625890190917012994400607117104707832913672651237356368790160705455941074467803898514211423380938587436804563773768944924050153600 (-104869801495876858612509/27125000000000000000000:ℚ) true)

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree13_packet2 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3357748526265187493099989861040672022668086512545653775312569225399853304905465547084050368446970790801253283047615934088412235762020335250188848216104844645454702769915107538869873243466324568535614673078462493735095351536962517693255887851176198 (-52450860909856517462383/13562500000000000000000:ℚ) true)

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree14_packet2 : ClippedChartTree 244 26 4 :=
  .split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357729954803115140870782478036475432022918769921509553572407715884139660288679625466436116800263899402104744082862919470460991473287812097761294125885301693090523613203073509352493280206757734440656694136640541834211910232077041326217837463101568 (-26225285581507817971163/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357546532312348347696660769033792971477094041134919632345647069383196684287945807553467206462650987276152216726165577570054082155954429267624281170002589241931243599041398149043924881276431249380325547208599087007522046919051237355600097670602880 (-13111926372781655778669/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357657283864569307914100981660871986737237731767038949638648648715856417694093756334970138205091543709283824371623420259140572376755185681339479437485447451171706341012483594585631890561530592767640430002555629334449093227807213371534487218110726 (-13112358924772168437511/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354317598417088496957739470535873059538570619246703821511413950641124152163055723607631458895406572080434272251582967319639588076742941728760902865415824452816189517147740083676938756220067193227302601160872396046994800398572178388547100653994246 (-26198633770249523810133/6781250000000000000000:ℚ) true))

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree15_packet2 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3357743004315735831275140810412478285230924101763429383810744044823865729284943736157045661677469704641230030782830229826094543103502911897728936018966123550066319998682808547183339774637625753166556202309511273193081124781558535748850991201861894 (-20980309958863736683929/5425000000000000000000:ℚ) true)

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet2 : ClippedChartTree 244 26 4 :=
  .split 2 true packedTree14_packet2 packedTree15_packet2

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet2,packedTree15OK_packet2⟩

private def packedTree17_packet1 : ClippedChartTree 244 26 4 :=
  .split 2 false packedTree13_packet2 packedTree16_packet2

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet2,packedTree16OK_packet2⟩

private def packedTree18_packet1 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3356908434587439010529187043614544348895479340380709283473604271276573903203535426810691927548456304363439874293917735409084306332858848633767770302413288337383715332224440884509409147606841479605971283549466187717971824659328370529211330742337666 (-104875476078140260157373/27125000000000000000000:ℚ) true)

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree19_packet1 : ClippedChartTree 244 26 4 :=
  .split 0 true packedTree17_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3355858691159025692998062648986138133777797894297713823868062427496104735995240777355967348187910694553598182173739356928182183077111836968550878801092202958018871307816277497948612888081501554708702683091284065717130989515804992973208579157921920 (-104842678858884750886237/27125000000000000000000:ℚ) true)

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 244 26 4 :=
  .split 0 false packedTree19_packet1 packedTree20_packet1

private theorem packedTree21OK : packedTree21.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree20OK_packet1⟩

private def packedTree22 : ClippedChartTree 244 26 4 :=
  .split 0 true packedTree12_packet2 packedTree21

private theorem packedTree22OK : packedTree22.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet2,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 244 26 4 :=
  .split 1 false packedTree11_packet2 packedTree22

private theorem packedTree23OK : packedTree23.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet2,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3357795254460081142980503426151047693319186714168233377424249284421014305733106031807603492350511869761236192951203968702872644435793908927843759752785950699157112168763092782237065943113221272499061150926753051407689715804168623558986768143192192 (-104903181088963170045743/27125000000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 244 26 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357829506174843050133489465448379320729003968663940490591981440815414616747194764998009895268320755862149012816828979463775321110399981927557194236768389539102402462085945487484090856351824479539975083049070191645211439953392989551123742260019462 (-104904249984711286051959/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357889205741563014825312723840098247236184058330070263496148758245617447950017412276932484622239564740334932092067774101404420260648091787604123107277002733637597068867573490048043593897304497779124308143770578465930345020625088810164416237514880 (-52453058308459447115681/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357832319243431928362080612053076283681586393403624785691897903116487439713435271156058240144098634797830643751775391149440011074549232790617146347823813255020954721312393732454789836409346850859857334443225419314640691724078642332999826729681163 (-52452171429285565307763/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3354269099030862091979805136709000141860154739985147773387131215992569952656482370646960218472093589596713852816661904767911147418204608784803110954862607594066519813271920481636225752452889110073857943865612085302579264373118406697341436415000838 (-52396509791033172329223/13562500000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3357878213936520780478279734964126817203240316527172235242312046074176533599805868665362525929479719368254149920960650915993932571745170137536080829575533978515577460554749150678439958256037220389232562120765501936729467423605204525211914661609734 (-104905773785934044512899/27125000000000000000000:ℚ) true)

private theorem packedTree26OK : packedTree26.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 244 26 4 :=
  .split 2 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3355535605022207603424700943793674222093087199102974281410133279327629742018381565458527716308072907153618945199258325394004789632114389256765887244949170409340735096968913469271064515813230781630330075131010197754626615437771931443625707833872514 (-13104073233156513455339/3390625000000000000000:ℚ) true)

private theorem packedTree28OK : packedTree28.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 244 26 4 :=
  .split 0 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3356486891050010349967679153349206030861019362345228682955303318136409702032768721782948068986513604605176412088292421904817669196865433658951123712782205516370128534123787314132866704221066936630477847448177849527649663058905653797094345840869653 (-13107788377873520926107/3390625000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 244 26 4 :=
  .split 2 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3355294019733672600838276629839868728935199648296388046358123700657079936901745758327763945435665310284276422227721501914005400933666133026010771277796062545587805208279973784435454024567401062706123373490603807402775397965221488421212719851167872 (-104825039103085442153077/27125000000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 244 26 4 :=
  .split 0 false packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 244 26 4 :=
  .split 0 true packedTree24 packedTree33

private theorem packedTree34OK : packedTree34.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3357765691192966575856197015910877609537328558116242281817875044005439873877715611987318888873546885928438674862106607650505679978749023032900122509815203088041316727876216619349679979365672763568347853309051431341667854289663493318761677245792384 (-4196090288144602728423/1085000000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 244 26 4 :=
  .split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357746025759775166222028594046031643478250248446735065605943765881648008272976960492595000501783943922557242180491916110413144098559382240530419202892851396418506098232325176533221159203263148395638437426630470359290592650049034077964975911289098 (-52450822247298324906771/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357592557240093764456370331387562283438213853805110868060584541482528777869079920312024718563084317765880536776560414554485414420503347271603058771754992950968395252712623038759885008763600555193737059755247593379030967469721285128769841044152448 (-52448424787356049317321/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356484598920048978364314857665623294935991588838065477379852602007013996383413010087446188182468775502525806567623328951129063376031332326853987708561196798729096110226680925490061167935805616548936663128300684837643649103705953869698185208086790 (-20972447008262873074517/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353443255024577399354004345766026042840250027203466399879587533724635257042881699359608739889674062473706343720857438508461406247072417278921900860792630634323121574501834576930067479984223314912528600573079607565209773408057086080719778244558979 (-2619180446955303708441/678125000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3357727063593731730339215587067734769934494940809473258139860879486485905448348881430057048370959958419319546128856626715146173578591964660437962565354057909302542608618613772665317806528523914210071576752307188843334241633873729419737852207776006 (-104901051429889783982853/27125000000000000000000:ℚ) true)

private theorem packedTree37OK : packedTree37.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 244 26 4 :=
  .split 2 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3356820239677791560580468518319133398076157956997951679740624984876020326446503957457665848455270144241460162750242769116220664250607067262411376229792206182686890027472419814304917695354947620222811194816567499161695449599994732209882776487063682 (-104872719459020050516981/27125000000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 244 26 4 :=
  .split 0 true packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3356768927222976574133494086809192065207392771726464915080149232363370470249929335098327552332008848966561634681605334998556263294673182129675228334695207508960994054372148703555176657731132683119079847226785774923729066160379580404509497362825493 (-1638611208671781372009/423828125000000000000:ℚ) true)

private theorem packedTree41OK : packedTree41.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 244 26 4 :=
  .split 2 false packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3357901734315556084997750141575271839622695267414796609735438479919527392159544508311738524057500955861480705417966451165953893748512887072099500989420178545246446804610034016223084751065776180752494676620262696101036544610843642673214311166726275 (-10490650937526744315859/2712500000000000000000:ℚ) true)

private theorem packedTree43OK : packedTree43.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 244 26 4 :=
  .split 0 false packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 244 26 4 :=
  .split 0 true packedTree35 packedTree44

private theorem packedTree45OK : packedTree45.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 244 26 4 :=
  .split 1 false packedTree34 packedTree45

private theorem packedTree46OK : packedTree46.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 244 26 4 :=
  .split 2 false packedTree23 packedTree46

private theorem packedTree47OK : packedTree47.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3345206251586254538974336621033541452746465616541070457125433970870210178227366575727252540556634690077067636482875138729516106011516987065070072729169820701146536345728072883119928754515457395597185211183990649035805494322583887306191314065113368 (-104509880723912045485651/27125000000000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 244 26 4 :=
  .split 1 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 244 26 4 :=
  .split 0 false packedTree0_packet2 packedTree49

private theorem packedTree50OK : packedTree50.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 244 26 4 :=
  .leaf (decodeClippedLeaf 16 3357550621680574305389425095059242030417445983892845655215316962602452387963922105995757792762062577907875096505487417836964749357148720931200468615995407730709698951785061610285587729871830694345113251392875244548681505045043908299987195609301273 (-52447769337136878856047/13562500000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 244 26 4 :=
  .split 2 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree52 from rfl]
  exact packedTree52OK

private theorem numeric310Positive0BoxG11S2Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (63/20:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Positive0BoxG11S2Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 1 2+(2419/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  apply numeric310Positive0BoxG11S2Grouped4Support16 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def model_packet3 : ClippedChartReplay 64 40 8 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP51D16N64 (by decide) (51/35:ℚ) 1881756218966705614413693367426539316649749071434387489060798984405879758205161508733478671395371921122608872215299004290465880367342512415137686067130831318341066995414771564066179019340529498798590956194138365140904346898486932592163355986149535267799140381101891642021491216434201877571574575563796644697751463320627154925050408299002868874561879937555521894609205657426766238332047029757861702234712438729638764703507234833720174862090342492044192967346856184918476103709881265898807467179351783106057948648188969772675137771853646567601732161987462242745607642881804676596843082591617760612907628784435667344316220031638782265807961883136926088347120873300749000878759540810352967589130498462252033103093456761363472538122348393635357502516032104141404215227528092705834055914821517654578481403749961385724847600900713209066511134353990730117241072702135708628665935387821230042918108602592277924711492868942455810972583941766820839991068348778005649280780639877858488388357722291454881142293864322456174997182329992512097351081504 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(15942931509/312500000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3414576447/125000000000:ℚ),(-25603516713/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 40 8 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3398441933673965415881755130035047706209550288969887150104918155685975475197321300766307579470820058349311432317789960267754257895297914904498856054345203216376884593188657801585910407879935913715126814444229473094908504641993370959424358925881473 (-1541026018097776966683441/393700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3398849880713214137874310022414901975564421135089275881714321304443144006381249273202677110861129584499622141128123429810494524703521179669170056163897141205096825669715843449939825122692673126846076586845833934123282567312832620904529760967282946 (-770605501974191688339641/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399184036795867906751615963985249650033934014922091573326847162733179517274457611949368464456775836931732717302923898877308083689932062045347124035984905689130664236608892908755744120378161755439095982686265438794464279395306947315952179686756610 (-192670315092075427463283/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3383232322987223094188215591700170825631642899353144970871408893017788656260227838503126941827098086918858576093708162046494403849941242089498341160587485656194617847585033579471404161822220236769491906166126896800715596352787385928393437234155778 (-191766147815832705010893/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3395337634345351391917570918409900195052253841578528853813167749056970877906216281738575219988706874334565517380949775310489279668164437812773104029498722806069605744623006990292048586457051854147723561073830521610817507171239945687492949472530690 (-384904593593390546789947/98425000000000000000000:ℚ) true)))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (127/40:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Positive0BoxG11S3 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (127/40:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N64,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Positive0BoxG11S3 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 1 2+(2419/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0BoxG11S3 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def model_packet4 : ClippedChartReplay 128 33 8 4 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) 107132497333939947608057749069825670429370869917285643433777502001382655267763239437495271218701792957920087509981481328559311533624841147247994154322608716194380778703288171235793742397924694055337502364272841581763263627603210222241958864210240884439523297896597757378774526988695012437242441008785983028185063495778793330760961187948932264062191372068918737351450958546486860255472459746214226399470389304288661966495107620525724796952686228191914437751846599420749292339706496927112244052948550892168698359239032000575398741374774243842494309752235202510653338697333682895629816920329851852394871516811860776738053299190596996798752697721293590563766224472565600284670194011219743162865302592205988000507571772865387959583084472798036049033997482052463686770149210225760935638717077784880009725136376725924266873677939823826108201468158017314388142308 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(62547765509/1250000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(4113261213/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970650310221/10000000000000:ℚ),(16748437777/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(16733354171/625000000000:ℚ),(4153060699/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16733354171/625000000000:ℚ),(-25176094143/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet4 : ClippedChartTree 33 8 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3421764095560903460062363987529887651625296444362888552138622450412111908203980955691623679957956766039624655617924401629674602830582079818050970123469622508322704684606028172033739402124051789371386226749055789462584907978722066103690325684686977 (-25961835823602936850803/6587500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420542754948568480516623013485076394679671643831324652285277420020065073798071342195597095772752022881919505750351076795710700368546303375883074865606071404685841254188894806997233936933990778957291772881305518703836915202268317869983428976054530 (-1038102746744323389518249/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420983364839766349022369362597615991430989199907015201819388843541964505138167826289174218127977877977743167507736713422794430870363045141265961494085376403705826414116774394628859046284727082254246564635989912016775625903787379455861906289201410 (-1038236488704788361832797/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3412949709794715452794407530968393664361897674324781017705962418287001649814909169093221623878332740298331642790864573502051971872259508425189422289000838213468813175240158623343473935757240892442488678122458148488171540495497800591762799924613378 (-1035798328200655215272113/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3420132203216182211446624796139417472724162300441992342243016193730583392255455162497965796494342546526829971739104674173237558692181998560848480837725149752484658132775846948169108535107715869853346069470017917303979386208757759859000384236032258 (-1037978187980111260894971/263500000000000000000000:ℚ) true)))

private theorem cap_checked_packet4 : ∀ j,ClippedCapPowers.Valid (model_packet4.capPower j) (model_packet4.caps j) (51/16:ℚ) := by
  decide +kernel

private theorem support_checked_packet4 : ∀ j,((model_packet4.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem tree_checked_packet4 : tree_packet4.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Positive0BoxG11S4 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet4.core.parameters p X model_packet4.core.orders model_packet4.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (bank : ∀ j,(model_packet4.bank j).eval (chartPoint p X)≤(model_packet4.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet4.core.orders model_packet4.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet4.core p (51/16:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet4,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet4,asRow,Row.eval]
    simp
  exact tree_packet4.sound ⟨hCore,cap_checked_packet4,bank⟩ ranges tree_checked_packet4




private theorem physical310Positive0BoxG11S4 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet4.core.parameters.k:ℝ) (model_packet4.core.parameters.A:ℝ)
      (model_packet4.core.parameters.d:ℝ) X model_packet4.core.orders model_packet4.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 1 2+(2419/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet4.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet4.core.parameters.k := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet4.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)+(model_packet4.core.parameters.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0BoxG11S4 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem positive310Goal0Off12Max (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X (positive310Order false))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (1/4) X)
    : 0≤(-41/50 : ℝ)*X 1 2+(2419/2500 : ℝ)*averageOffDiagonal X := by
  by_contra escape
  have hEscape := le_of_lt (lt_of_not_ge escape)
  by_cases hHere : p≤(25/8 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply physical310Positive0BoxG11S0Grouped4Support16 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(25/8 : ℝ) := hHere
  have hAbove : (25/8 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(63/20 : ℝ)
  · have below : (25/8 : ℝ)≤p := le_of_lt hAbove
    apply physical310Positive0BoxG11S1Grouped4Support16 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((3522239/3100000:ℚ):ℚ):ℝ) (((36981639/15500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(25/8 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(63/20 : ℝ) := hHere
  have hAbove : (63/20 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(127/40 : ℝ)
  · have below : (63/20 : ℝ)≤p := le_of_lt hAbove
    apply physical310Positive0BoxG11S2Grouped4Support16 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(127/40 : ℝ) := hHere
  have hAbove : (127/40 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(51/16 : ℝ)
  · have below : (127/40 : ℝ)≤p := le_of_lt hAbove
    apply physical310Positive0BoxG11S3 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((453871553/393700000:ℚ):ℚ):ℝ) (((4607388153/1968500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(127/40 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(51/16 : ℝ) := hHere
  have hAbove : (51/16 : ℝ)<p := lt_of_not_ge hBeyond
  have hHere : p≤(16/5 : ℝ) := hb
  have below : (51/16 : ℝ)≤p := le_of_lt hAbove
  apply physical310Positive0BoxG11S4 p K below hHere X ?_ failure cut ?_ hEscape
  · change OrderedChart p (((60969263/52700000:ℚ):ℚ):ℝ) (((613807863/263500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
    apply orderedChart_at_frame310_of_constants (a:=(51/16 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
  · convert tails using 1 <;> norm_num


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X ![![0,1,2],![1,0,2],![2,0,1]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (1/4) X)
    : 0≤(-41/50 : ℝ)*X 1 2+(2419/2500 : ℝ)*averageOffDiagonal X :=
  HlawkaSchatten.MiddlePrimal.positive310Goal0Off12Max p K ha hb X chart failure cut tails

#print axioms solution
