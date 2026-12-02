-- Prove2me | solution 1 for Hlawka310.collision_cases_95
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T23:07:06.354716+00:00
-- url     : https://prove2.me/submissions/953216e5-5705-4f87-b9ec-c45129f005f2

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

private def supportWords : Array ℕ := #[574304139480130775884878944135144822103402009635544730789528580568036081638861311302834245655375278095078473858160265763555876872357290602622464228556104481855089409513060315986386003639363319974180161526568704709895239492458794658276110241098289742440533113220270154859787725819229424514029743029881680989006986432494971107396571655238043381211842529614717337895174861247224828851622116744107583328235156028017591,
  710538631068632562462217708394659944171561479991940447047991322194898848574181966355169015484524397069527509421694267113553567151429914928441190183789097355601591860997920352188205728673279725552258678394922023383940098706256363595268842915910472678662787860224088677498023434881193020584380904278108448307174842658320385332962166213063082123258756049111692186063272474179551548331117581132593728991914675859795323,
  578495774093457663838675910365133052167600403541077453610200019065171082689186525702642383027914575727333101165381605593200436969471737615982244864471875552913861662878715563546841160619770757017734729151676101831389554727319334546258422901793873053465439639969219767787383842064524338675619181029595123491291887360752777267524941900611239670377146093680439145269658136771659979955604832219550902616577120327912312,
  622566081096493567836019633370836935848842383516869687340485224141692438518437026002959672383594836942398122537428137137015857121292826282173912452427813608600838101327911317996956793217701274214044451212279072728954713124377923347086361664116589878721111810286732704040675207045501589827821649624875272263877674852816568639421379226823636650337803462396962012290113331298328395034262444468285492091308564551198004,
  588172993626288228719533335722059665192147358171373559217952369951085220480979131810350170404106764809786524831491202417965472037594318324042001988911632649032164347204493164216453701060669414820138706369036860402904402150377164077404210261688019172116616768546772097145092175664695644023229850219342269663551450927542128157774914942759116880525281492748041593729824665815382967152979664177070533157091011125892458,
  606740114631009115994409059977655544693972751806263633574575011436347501382469693470393204291949633251555557302308719773204072316463432018450302932040431166015564146094876191844650968912765049591217237148272492807409710986676461496775614314419039314742806984511412304773536030219011783986487813602299971970845323255075892760011386447704856760719476049368565782708688650018807942308853085922457580169741718773600182,
  331528430169989630036320225732544341531430050341885377558893517776948044688041126793715444896383055425705868216952096290143247252349845544733725650443287022632936345308267866678829438349840165414293840018550750702940087920053720096959865734342586216654871830094607308256680804355258881053711215532446894157162246823098736075668840821273271554617753565774310438139479069997110142876699681850662222599909884495198068,
  564654506779286698660657720032950252869688482252919487564267645201409091296375657509118245864182359226677634138272665947495437132556676228763554629173403655391849409196802919399334469284559383484556979553967168301250509283229556751423287339052436300131369622878694792431069143468602865588384146794086397995043860593954521878545292223790100768630956884396584251844606541744605731532305749475136169165709697929887778,
  621461095364160271136441522210815316831934542600968555645328724914627664326994613590991267750100977625420785763572614148064088775481176516835269946144661265738322188649409769329610806728531088834574917098163235131143107752456634384427541919172499609472051534541577324586609960305713711551671238792727806714621503108935385437487142478417065271796423711599299216995421847620838532831606184893626953997469955536132626,
  130013254644356574663071720952104685814680858716156363185989746187918643990825487454882703030498688972159690198446315477635609200113193769850805273058305751820054752941242916711992651928273997626208988651268875721840229787206723301740876960667370959771120155436926609076104017922473874719493311279215395554533978498216000010338869524334043101992520481706514253129273916524476121807999702225206493619699179949193597,
  251267731544162632578690550453812826246426584903495846425886582925993706088683921569041509861314925622608116969576695492118999540578686467892558853177631411599876390867218402831293397852450991837103866353227215805334754377956394908640199078064443874573916987847850467602899571731829781926705751615492994446082701028400338452631636261480914354705381659217743956409018063400649815842832770154540207039596373202255667,
  520622297670532097849890659048022752893012391656532625645761391329767142486446920626507226747237931595065353912360038719204262246613029538746021828949790576170210635632699333398976647235176208023712207854373706027904219220971493383057837736882179713106573122173789453566350409690814958429453755717768457116410484527131601735922671169031685759965754365440985886523853685292537487154510862400364486651663382783758042,
  436195900231695322616264269697458070186902325619151130845170956068526756286213856802236843586056257464589968840031055314574702056803803711628092780815247727385289617192080735484214706362942926017705185111686390984709864143340471011578712825464943334433734854548083270167725887973539527090391102919384259892296682137382839496233558112776781101071663780290060232187226961012814483350511861685681890557609418978973910,
  724398201257614425224789104189950134019675047696574186641508038655236999837317816769810954829229317267176111316166165768512148085479148009366443016195330640575216455639885157441528199974117402870630926113684144653828600863911647160507625170940028781939791432077021658262303514224414446866173497583963298179931293012565741152818182422012465895444974999840936258963443152720850454967249392629533891701325845283416418,
  467948765109826921977614898812096170028625062585806022023313881164351702563091904727787873642599000681948055167547372962038727510813904159961105544040343800562871200664673100017235819117142606039364772618711106028019548655738925974930442026783856106609691803464420993137849455201165570595624442481514391931093170616852620704990120401037497717029627661758107387543968714401347384292549160105376370803889654672459654,
  484587142332855021307721361149057970188667117118683862967873551066907289957785746283284099737115536477479556890257267459204865275135941129306881394214786281804283887985978753287789132378360662421667361330105121186094660429637184177076070011680292476755956979141670325745142041414662561251658911423476964496519222670523151975068554414848733800896503413610247980353478432619746396185284448513578173296159074832746386,
  281936863293519788328042604034469541491577511491387403666486087830291658319143407682411235702295406847472560837791319955760013291085877435929355000045885560650512294368148373502770840294271080240643372817662062094385825306000876143168496033793347575107703590887125811648508460779070137065651532865760008651844846060810146064200891396332224522406594713705230946300669572591522314662823243242542528569647402627241623,
  429377920278338339180264247685585482316186794204301718139967396963709612975515536539275807181963523317705961491705717000968245410896486122302550807363454619197566306932497838917941301564654941382675377753064609020435131142532314689804378443303130899289907239135939029685251770675369918776195960637579165940814048895470294476536828061337173443180760024961695174844088982438634518093943907756906146767076573436754488,
  635927245121734092139544414878694846412752778885866251230205674230487174280454138305784567492300522585128293263281538758790367424489165081685904864067724516019079905956794980199777208942521605472972473871735171332934733036949080218409169134493408165354063312218889962731072635523193960738800718837567010355857404863024753765050990271982507600475576780687481226147149895729257052248481175482874685462926188460322684,
  355274193027380782028641274931657365356450784528786652651563114020518337330408770776144009088111587325623154031715958522274812210120673705682168323662513531234141345127080811437462205576964317423309855812248760733410831709870593436530708562760784814082301783455341495759663937852091436146683393437601914200861242506042282817324809743550160402813069542324662387215688381785867156095152497003039046639516341164218960,
  483478280823457605128829147901312440502635465020430566418439991108939075421092816124808444010836626386014015121674952324393838541697629123306924060618918650279581953464714172520493291741051584900269342283007470652674786700208964354374974843972804197559793530595902084689011266573004086126596685419098505779683667336115777847498925111598076479296579280822852122609255970042989731287645809070261867071915562076792711,
  352942046652506889734789255365986547812624822477405041299015953939849994372389167271158341395243594845455026981564694301755100495822071491960502300801114488815061330676991875299162336129109885870793586166623185993596989465316612608372450951272370568785154148241597776682897346287059963683617162025075118948823805106391660965097665476450067042414624280384454087869721936213640515272188819807679968949931684310406567,
  654250004336957210453327969275936069431278194008051768416024825514930189006990654251564812388700944154874929628992666010263226351863845019141912421643536925837691856483920315947122967768230070058712708705954728717189508509025846472031597474397732785467538956043918962982465876342201288547972688902416553572427161824001774933586447338694725702355454887504083012380933400036538973564779529254792854933060757987850383,
  333783496890170854309336546156472794988067133556570140332026316207301291649973234294306059500449206683535758062546306421486469484946522099880258601501638393693336268237778168445957022987794562827774723866546900810119723002306869400794618427925875831254940937976643564835258468930637360831608282171111376393301475116072365339985830717502865431125995131316157336951739663685008282091874020545649367524067072970025979,
  634657140489676238036616673456660880512480543469985351768937149549410060359634529243938457781811912279037618824156627518003433361578196775435662570591380833194869880391986907584982089982576493275159770637946854147363697776433148645250700301482648350385564525539451526380084400260432806653998200893500827413894305182172139444186086875106324956125128865318117784372330915845271240698191619049764879130424447206881869,
  378489509912927166270394574940424563271304718107932101447928634051396425224306038225797400550590237210777692471288504362190371421884621248918545782136882893265510813149961142241203857620689967819647038665389995130979305488578050504939020213229080507996805573822246900772393403718441346553399029991061872656163027167339784916189927876107346362359216936338137081907059878089435730136735128832627989431050118059948792,
  392662688102566895376108579249219115272211892411819888037110842723223775787057296814680395781203276631828394427363225291878474591941693766939153764844969596739246150889646962322241569534277339676664879878691716165124651955191693416120094861012989928593121733546317680008279975732218087215303673264132180200391617971798088370949218215361971744758608422501690056862611230215809800696161093983183361214529060455681751,
  419818821373494915230320773239069583318161486062782764791885366507005049031890134570085799925265564765377150442923597111038274611687001241996144613860922272034023522663579076504292856114825712215712108656223380324661232756608196929441120892444681409270468208853535834760404372314786335257595742739427370382314210390389638042812072591136225365315538715147792217576305209597463532848381571866847211055954681590841922,
  740096291575424079246969784194640279399009020146763451357217693653409541057494982621398687738525165511869107313965527224193731707132217957700019499578607411606048814076681895858463297116717282349155280551583667714454131985459321297997192296131349667282676476975317058219611145501531329436391030322509503273388849678889740159465695040423966952350063392535914882199234005968668681392725240601747924554475366139033391,
  420899791098931501763527009628629530229246235551382472740735036863412503967158166036244267969315736825152937488828308868169912867450119308237841707475614639742765535197074421340591755730653625015951584899394244174256471926730255349072069064060310125301747778205671231181427824943084800377192496877084060470620764562932935362446899335483602144244362830172420026446594190125359298826766397275911816428267019880296534,
  2887419234800881633476445943375609725694422407240588]

private def model : ClippedChartReplay 64 482 35 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 482 35 4 :=
  .split 1 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 293967569681610252503044310119736264083619351607398871349032284745986034780836829683404127271235041688766171123043089324424193558134710202405791002724345038473816974939223301412350112513111664639207766615312573178525986740481693740134783882178816 (-1868662150993163206533/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 795150094691500682097184941618949962677758790457870062858996723545072864915005809714895752474834405369231944137950602640296375725585862262833857347770736248914168320797414451865643566500613376753932167319933199858391942588654967151006908551790851 (-1867281172333803395427/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1975655369888550021306615415852888835006191800033442599062823530960846397612286913968313547243605801890580467079166142691227727980962794231480073430292239314782232822177272032475508308524142017309661073203004017445123002427497838866340350184632450 (-1869679125375494837703/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1734905588771373624082412201747894216090552256735336544387794480364868087847800878682702553673172736816236118175559946658975741631464052280797994924957863528780952660389005364782241411196658606545922969150400358983393443749303430662684650724434050 (-928181422414234185789/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 949004786177867577192496578159335636445269244076955939196308429910415079781686456538676221927319693286564187527251904930434118621804313004011370231329177617160176432733083131400318911164468253721536228966628902018129300456663715100654052860264710 (-1879495217159577012609/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 934335128378600490442523926731062921767572845010866329077831642746161794622773201139988963011276726966740371180230652773185347663789086873767786678290383534767512424041467327877402049712254217284087812170732509992211159735702686302447701681279238 (-470702285759916128259/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2087488677216741770609552015025643312083505276352928598102029490344850536084940627753307135624454546010472675672542876088353510600990883755721237424404663577153031141457284060027533400186664563065369330742546969166126230100459334344527753592561794 (-465737715966676979727/125000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1740474761310191476122692526473029385446026083429821945271177866173093169752871548309879299376807872556269734513255103256180845023008320352686003803167734423157062360759513937683813324851999051488150667737759396222815012799599832720255284548632844 (-935475836579795393601/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2923824595836147998607500155903676402053474778730923772899713664850907862063024944559939346553437754234711441619978940331043201338503076762131775516891586650183393206425538613786410985922395746600405846944102913756786283377280628175535048612544782 (-1859423553189854632827/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2341578941224943523218719862099524129612981658787870984256765740448990454675133590039459028889333112414666594502430465075426399770213954054600441353740397070894067751625725107182639902098681132000168206883756259554698210448908562095559350228877583 (-1883032824350349788103/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 314176107438501471922214454303733784281431053131905034013296099179600481598779772283344572772915881895113011829573230046163622242970516857836622867543146938533256634891768678289921071731531574382600565754659212673541192076267259251283466353262848 (-1870454684566011942471/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 930416654068959933890845306955557591822502077148924647358486395972595788502980581372132313751283704184928280542178462062481678127026359963809636775657325244446735285455272047797689826814957005665429294936021286159609914870708384352231488147198211 (-374001750732982009377/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 698764519096712303237814695381216184624280129183894370998239375608944324911260992795980715860654168966954013558058228785550309197027939907846460401130567652554872013375495700259014377136396097268473081158312604316905778113209021192942204063265030 (-466759025174022504993/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 304518738785181111738937936527023864175212589310186162222883053330633217540081277592936287858402365134063876306042862673128146433762806131553032977313878583702364092758602129047310778217213225692375748058609098266478365720520235055580295091945734 (-469731660241322987511/125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 366139813679277421459864746845420543310909361879471292875343798225390684811270285504671153784869303250499701752705603351368270590348143174857053847355975982887216035421861134706082681065242423626929542419732473769557858736996537956291554175045888 (-1874492877210108290007/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 914794433942251888154286314453234557223786203390665714678490683730836445353536543925918300878478456167830876435972151223353915143178611989268516091830919553071710576481567418073898174182457056485571429342071249004962637786734035779857955484520707 (-1877177434821211512051/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 642767758095162346639154708355647826048250892195324056777802881351007646193451542591179669583118682014686743757898467123625585605687130061907827564653586234359681349724340029173860310122217581427228975399281488001744511480847306414828148545995014 (-117225177467208813033/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 478239112270705720197289412932052025045464429175123126475147625279457101493258957284611308511329343162570039936390567980651340280822758826428015194626702286479099830931498839658053561387114960031756451665914104277249523967957744768098297130590470 (-58832943694291297683/15625000000000000000:ℚ) true))))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1905783069931598314246557651257306885330981297620555127478748134433176191896482114300658374898712343765112526731199205516394048416062054486394515833302488899027444389680845769529668684754856741577590236450413935615481164182157970742195861476778252 (-1882370906573906165841/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1816746948588412711593461251432920737299969415810984657116624136631877224524476759696748808483141700640474429951589179077380004155692614851001029410871388553222104953045957129260068978390557476201970945837393974973620981905730046017594837062959372 (-939921982013148831231/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1587140461465833719236734587590640654052414781000158854838215405717175539264135468552977322531999980373765956481780619959267805994605521649247810328459151350543620031086320797427826175564393064159316507507816807608178432119097865533947076843970828 (-941352034920495610899/250000000000000000000:ℚ) true)))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1623073818212132759624467489405248004782584054017527389369315461467163244606333197797284922459263447063523575729114829537520278446155445426023424382896731152466929773213125045655781791768344285478342113317426534070437661264666864537094931011780886 (-1874848194810384735279/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2149931272326513250881763243691822677944925196567832062817649783670973108380975516877535703065656318329929396859983659310838778846040896947426714031249296352192725860921044159621689307482541947101158599560592729109536741240517982139867971465138306 (-376285977924811461423/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2253363402407904024503640201901267400369322405724894138074504600878001748249219960868851859297546800884303533833454780484016954605808840549384783845740487469273908697176546776602993339791959506509606646665123644540055744403542598578473488837673230 (-116422641763939934013/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2391974570102874222769396719628747688773334368948408756581256506962827974880055746836528238383832770401117796715882205049222840079934166408289265587139486497848856847805757523348589169331849809365792509032087810250232171318659019399433532561428750 (-469779362013027838173/125000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1388586370571617515980108267367449722897185189351481032223810379860140528074188235279586907010209895139446189329654419307240114805629543401922296861429044668177871611223671772216082488988911079098304332085419379920946648108201444112315365093556486 (-469436353308343603179/125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1114298404329977420432470837258601052964751364608428013837857918019046391934863664967411816854489485293398012848925883679010023189358678496491047233124970720493905149143330542495753118390759137756644563311095845703266205208852624739134445697667334 (-468995153112356993307/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 807433488919463370817044825868598612049840735137478324322497373155974052120714682292661424819716012681000484551940996670674889929669171945817485603825783686066258824943799991718140951945285277795343862459249281759832184767496254443454972995035398 (-935422418697890448867/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1415706591804433979049698460162075742228593889517329571898245747968668091019409354533371852566514368651564454128233116749435762897118662901760083912908998240965779026091833330818286883877723863438638268607112277700748367894504738091632862727852294 (-47067321109841879169/12500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1343711779503316295741389230663544740438699679217278627560429824756415205312405059146064858547437730869205420098021140722169336090470326717294013168744613069298554806470637435706731756559546736606632363088786681495526195579206413869028715480883330 (-187388960269607498739/50000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1622436111191194664138344592509282636537218900018006893015122501436252855219042490926666550747251216873507667138215813683519990487532545017011318316654163830784163926938993339810285847789339354422476283671590956795801180022326721568973522029793542 (-1878432353826254769483/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2983269788223684014088851590428939531995093871735657527754375882998278741298718806449318087219515081800194755659429221359929851119176100257210294714094664659077654388446058817743127108193462144775702166001513198948959757760349398790124821189050630 (-184966410406472026221/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 586277251462402644025951468549999494458090025728478974639215505324137862408236287286114901079525909729347865170275111474793798085039422123405882679703105055991105803806096176090625894481598919321216873824154631646991891167375876987958721257758982 (-469516060337155860597/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1110327575688266169158298886425970262591420802640998551484225411397354372503941408972900735805534485068331548652811890110598807315514331931927950315201807668892662595255813004574994330039271079020104877627669706252239721535610656244694294156779782 (-235382814923093809149/62500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1037578157738183936326606630160771189849485371324064296055694206026305380180573637602443735317442914472318770588114413217359220229277033333082819048917341990375984477868232439928317006237853594650945611488929651397320942628724267557303675375882502 (-939151458264333691107/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1779108742042600739400119637686457730398710625532377930438081100251721275406347184796622752531696153041957353168916255466090469772629486674354971183153366516460542843810123969904316189213030820416372735552698600245154502404486680564367295672545542 (-374343898756857598071/100000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2523053694557279283110362364891471800287547010968978948319049008803633818990314122714011300258441336187057788795778685479809010959398781085567849595612032382103430148820508336253105334106260227159572905294266928158143247159477276363157084707045506 (-117068439392219010903/31250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1797540071624610249903747899446098007197858131577728149949840049687272098371169098527986549067484883028052942496300456497826217829257455321782614392542508878655992020890596584111046458348116749869731637762882379283457019677483871171537831480131714 (-468926540244469228257/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2882677190413445347913616292307729258503515253374923310407866116848821200928147244925905816301014355621979118019331182163509431189747767002701812910766097813704660893945553237803994172807627552737402549252024189604436910216116439485010104722006146 (-58775094830571958419/15625000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2708154962145435474129123474373691516165210385857283084343374226962831152490036812933301674164546454811212694629714270813383025147855167085165348133043461003470727304402473273470928852738893187984452712802845225547607911661552010698746306799223052 (-469016322395152924923/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2441615827754223390329042077717094496379051304556318412184177409662182936264513912747512914483947923467060756501519745335831058118074062898845261838775413624164769042656012775487218387767215324607581835265658785580753057401801009359800247546355982 (-936537408158585901969/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2940543495961614194460462971752338762008110260348330176090553396607205387061023729471564085413485841167670867050852959981888128820318052485302616915395390063882899906284771947686646563455440664947886056620153576163861626632848953785829635907289357 (-940650234728140936113/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2240293208523792610477410298779323014364353563285366413931298381922065947616195393240297729056272043604854883003288263334922113270574757015520126034386063236404511532340950870067158652618533136841386714259882105160445821937645075337677697547092236 (-235230540932060042379/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266980830970895186884345554617185931049089524561890634946358141382434371018923226397817080831510132282818676827760875823097873393353341209273321450823205858839768697394695567842160343758388841837508539307008206400084611840864188149898869454307596 (-11758754138753261739/3125000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2325515616315341780816208272950383808683171163318824430225566384479961502842144699631637402216113676916030621379986721404654071048624776615202629479383644025582785740025142739981369687527029823692489543457264417232317201217172043002635298053624078 (-11754927497670729777/3125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2663489241419858296290406560058164729095654405334557500341419242946094752451415069417640815262917940231843610358417769729688537789680134050041090867796099246783621965543604447706075614913838521965018150297350036918143581735738994831192251687026958 (-58641835149253184229/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266173402145094843320402541440092737566938835769413994573051852784260889440055369442555857445152833089476098808608470215103341254660799329089750763572447320019628153992724998294001796061603361054928525764983858137245223381295135150724673626341646 (-58779239338937913381/15625000000000000000:ℚ) true)))))))))
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2638432926935605943611316060384169088133267124953074797590606128138709328864873089778992215405986044311167587062432999342813884911594167450200586078768598501485336442632980367980176791662133200517864424235650612036038574488855030277459726010749058 (-18773682507288235479/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3076145461674433820012250154216743733929647343594928410390199379476812859082980895755324279549927301720895843455252827870654201082621698278300760456637556191592530982030220133391444077800684006146174449442511697266495357018641935550203736877768834 (-46679738255919540099/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3149048790942031654968653155222222688824606492975063526608517154367987692823608786342989289831352812660425621188357877058745820647793699962027360596120469765822779079695810933137005057405711711368714185324773471069063996554672073851526750283313282 (-906742769410702707/250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 927433629252844258355664308009553650618398917579711374756542094842219625763190421618029961823226291184743243702114293145829182981193856349788030294269955255471709091155180248222270896824229893201439789568529620620966690588190399820983440149561627 (-235382490970556377023/62500000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1373860633729092473279201343215819650665331295850830791665986264952036157034329957856924479739387020588365490215688426591771739312398314072063681778895157120390065879222935593889161461587204766105671436722776122341008947040996065332390255551684870 (-469513439381165469927/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1203385447424007280294591575493871875416568169711010277473194122873337057678481189731753558327854708415503474958621992182657768672356814567385508327749224058407637191645028591630455880502183994589148455195312955809725443350377565029400360087249158 (-470042383801925384853/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1471389591470599984653862176225197969825973927700448701384222998103681738754888850753323003868710232525044295215493481612082195755451707810151439712098446206065433721080187646856158350815202567181337236838366627688626654315942838098855937107988610 (-1882539797662153580259/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 757778113831307323417701569313370919297791060524459741900439455350675700449308766122789264364610724906872699542737383155216349471389999828809771728028330012230889939409406092617495731170005710177244195459392383339660230879926394853252071780430086 (-1882287682849899422031/500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1472253854700667842192778127685001806152027175888977959495134399215467950998017946983142829965835051684916791872768635309431421892320433184970122089476714100870620251150227786703338676220283283265708145714841575914395482839249555617758423353020546 (-1864228611157608916671/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1560751221315221688699224060157076474501317643593462171093776995739467109840375369818932422294981886884401704730152757892672792515102733271319467515570814460656668117134863852252190231972553249733444191692847377683946438293110815582243937968382221 (-187785840776603495037/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1281664368436418340817699668321752921654284754351064616456494670263562002583118163058770055286196453942788796761870419336819741208456780511648576526411882018768879262910454913994343631989781832630734213071152980275390172270557371867777150499516544 (-940158358379833753281/250000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 1773401911471448113032840352680200705891635017383962165352388171788249505745206236825813354140172083744451639890697337743537478000775350659381800036285455685217334186244851824131540496699198518203834812042886029155788189697952031512083145796432150 (-374221739316798073647/100000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 515437959178026667441150552831526218691966923356332435553595965313619483406827771600562744262191159346318891702084928797144708910596019451184102091643610090408981744752269348066255058617939437881217148223734415506004563615894025869009567290863878 (-1875856561286336628327/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1433487425322198629611013504189289487512177507355739206478686817910801909242310876997962652789238049772196872725178709155870745738715998647339762743846872292887383543708068720690046134766303142268907500505617307200884328065234943198061513444167948 (-1873885165328750036889/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1926955656712668969436540727301777523156226260928947904012973700842115052256479582415309552243062295799137897974185197392709498373641609633692622923506140611723965236696359796684319090811626289335779190481897760857397395596040917420319031534788886 (-233454219656036060553/62500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1156882298018201433983914218928351911972299499882323996239202583753335168227324730083441278430554101573106229661933549940989232902485648693830754521209298945066855087846911135613825951837183666498093123161974789156131336153426362148580041653485830 (-234943198116232342053/62500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 759216399335093033448387635975056946338999064992200713970518746310416929552378029074859478461692376456583121218223165945807486910206339218348401070230162865528243023084924977690439859351487173068495028166011633551892795355576955011746520677470470 (-1879711279235043503487/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 526596568768274190790496113683676497131867436659537873268082908797950733142253686210602394698150159681546680698942334412280855150009754327396358997560786146544287427952161649894316500630720857851049875127851409423659924580466867885025282640318726 (-1881711753208937411673/500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1920630107333552530145069685838288838935667330298879747047022807302259325094370648104509889618957625406687808839420804608224410953235773398935534682279902044668924472457193169101345880322363372758834030338001750118185577643128660604414608449085726 (-37633390825579650597/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 766348596132068504586663388437483048652470687519811979828615973689062241469461645538653818797487062354298072768423660925664679142548886067841131946254962723025963666118212625915863914604139056119660671184537583190805024425907741167089478496731425 (-940868284514963346429/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2464628291627072697399931385844726399322623341681539027673614200670961836884874623833801454340808420168792336082871298017841344719192150261408093095728985191093201404460675748823137840203989211992021284454411534618623005786779515755394174473638151 (-940181632213069431399/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2973786126555726286273665548869588813921624414264478782709826085852210462593674102016612035203589639886301772693308932403926343681242976867750264231614014689599462629292148091886328155167374896981413637791029038090442278612244418216480012763037958 (-470280238740665013/125000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2152887755319554242941060800146997373846803801050281117388638173040888332990270337283402218548830698465694795956718062995719114699070668083201773100167238127986019361350602668917610912246688715938521367803224435150521831322592467293233963727749376 (-470758400229259133637/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1714245345130516835152815302551959381144998201959162811036450337433829939957972090010242945721877514636332035275175839212845319200085914120614331141587294137292784768053203834835248110665005267368794490264655528261983503227451818120543895193547011 (-1883062166899617921531/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1292700062557491450210629187938449725761536923467670969919178480341397470146826886855375517301982354199317267491717822926414666096861890658666287753877894178099148856993714255525718115504256989388473589226755529428880346326944956610353522477867294 (-470579640607833668991/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2138015504488025575603489501109049510532631126577034782270260737836122830855643666445906418715967995626330215681334919059001381829213487085313979170245064684783845311784257423064251366740592726105294823596002842135010873474550561303488108476694802 (-470763215916367413501/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2944720355830528764461292650683904319288357798289226753517235033246306302850416961845844720263366977264452917829021317698738305592158198230348158039566066550658995637124662421966681018325457243976841572155668759968982650547345095503506926714388743 (-940968553515497675901/250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1876726910524079147613567339398368584653810471718231342136681288948135218485106856978696717380022515663651817388661342320343650589865492158791937850074472359545430645861504965757883723664215067351553427172294542084074929097113253555888355288400128 (-1874942686619933331/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1749286933087212975236165765663399546509379969481473022789399616771719628840048476728111661328126223166656681781648341876046563231379182643150421163845230801320107205919225729023423666622067399081359321525490933443418523608986046167110167159701763 (-23506155952113837327/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1071296978331756498290926810730978995793493801931510933040676850257687362126927443566575103445512624654408966626090790896382786198770804942096853092141311436759882503861829016910704250022992694882147909213952130298251667119344840702028562650231046 (-1876322750308906342269/500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2717334994734314130756526909493808621529854359241527440991619492690882918988469176597610273159030218670211390390185799671406432145725670472244103253936320503225468537949918419221279636880559279297803884120472771297679224788006019080446409982730508 (-932937658891605715119/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1663732452967519742894794503635973298283620280742312693955048466941598986750146628411948114849568363565626535725403607217710633209664358742644896788614684008346237090617329851578666125451723040719927481672840555903790754436784924340458200996925708 (-373806154018522284219/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1507212509227854127465174727264859103087976556949419252328328137514471672989317066968742629956606309155550433495080992827006548987035771643646282084561913848136224715561396054298765269389472841508041975229287000122538152891534602437923674637283596 (-469926847231770556407/125000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2937206232878751411418941493148746253939979761769996497247827793753374349653434004161193652371815035690863552754226539124211574042286432745883928630547372324989783172250852081842535624321482883783722800229019862980434135046763478259991158689460492 (-375646820380254202893/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2418084196445139164122769729435405004171019434664253210664997010229636249557313469889736168735965725941272017257348622260818080688671787229790541045037354510077993805610480039543233114207584272812405196508329645627838646479775614754085392468086914 (-938769196630405963491/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2579972230413381195609839088113142087617952175165655064339648306362073412241240879367116177062131009522771051691942005704659896673705706783405409991504487924538993673448135328997452380297404942954535580271918365965257842429687799387981448670040192 (-938930227347814415901/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1556339626500724402537640782593616195586190297019899636746584521133851135218491411806852012119680849634941643782217419761478675910436018914502501929719150363514452848135113332472091995507157086132035089417589399805422421531496234446123059713061133 (-1882829652023980950213/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1082354239312011222320994991347816120866232352383751757485393151330647875775428429439140727366025490261182179541388260565064410267429884066333242991616633133953325815157930722560208747542859057082518584476555951566423910477670569468283791979286796 (-75315031475657262471/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 889667141569993225962034146543064583153993930130000430142799493342109026234792083255028345431461004151414242081168447614437118351671702996480585005850390849908201696888257168332177248527563503081355898806764020978661562551853689827786989173223693 (-1881201191432572217607/500000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2404142602471762748741134955629824817429191250333270812120372196918608943746847656324924879741292320039523695924183283227730563106578272363014291038074295798105615261437924908260462676180960269921457729422734054995743696322770224588751384338579586 (-29016054435519392571/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2968094168782390522177669947022238529625476194424836831527354890027484976659640788198163624385589307650384601624571110503880775720435619784549953839454406911261977497381166844953040332976841165954044897392701965665143583034884646190574714929860738 (-938601616197010269087/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2734388207224022605047156790514872147430091638308619546038745534545246544807836126471853446607243176852548465185615703281984942812052019605429937260485476759748692142543057382113413707298858891986168325512132451888567104113977898325579377335054606 (-927749272447806041067/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2661421974617146147461454226276138191874252475099113980287388103257659874944786684841462495335446476468437347718477947941917434675866701107586262097467803529857748884758781398254350904682412899453991370667178568339828643202735931201092995274789134 (-235132060537360568433/62500000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268819223387585097126569321177536757653092850997546135650277045659411534083203377278891773474884831636733165839741107651594990401883071532501206541316800984068338080580213682229673631398705419848832163142455879526300290772001183550666032649597058 (-941296074829126121637/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2867369773499376546722610533598220070797834588916874357545441859763181140082919789848458612957536400814557788360693369453753964642701585186936648982722271810493412882762303541467309206913977975895659439038096790732855793398311049960296833247334530 (-941406442339222957953/250000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1765721192346574414750202018490776464558711886482799626304298028977327200325060921063231454062437928893546637624147735912905213483500259331104291962558724759401173547672447291608347335816082463662604538808097289178570160194996347905666285824880918 (-235110090222703736859/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1049602437092793831351495657317359302946512263419839692179729249984222032128347976014715393760391235842013206724498991768064943506916222438234468860720170650207434973238165713902291641309928389114774513085363225628833787601751089241816309256233090 (-938457258547551440787/250000000000000000000:ℚ) true))))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤482) (j : Fin n) :
    Fin 482 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough482 : ∀ j : Fin 34,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h482 : j.val<482
  · let offset : Fin 34 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough482 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 482 35 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 293967569681610252503044310119736264083619351607398871349032284745986034780836829683404127271235041688766171123043089324424193558134710202405791002724345038473816974939223301412350112513111664639207766615312573178525986740481693740134783882178816 (-1868662150993163206533/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 795150094691500682097184941618949962677758790457870062858996723545072864915005809714895752474834405369231944137950602640296375725585862262833857347770736248914168320797414451865643566500613376753932167319933199858391942588654967151006908551790851 (-1867281172333803395427/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1975655369888550021306615415852888835006191800033442599062823530960846397612286913968313547243605801890580467079166142691227727980962794231480073430292239314782232822177272032475508308524142017309661073203004017445123002427497838866340350184632450 (-1869679125375494837703/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1734905588771373624082412201747894216090552256735336544387794480364868087847800878682702553673172736816236118175559946658975741631464052280797994924957863528780952660389005364782241411196658606545922969150400358983393443749303430662684650724434050 (-928181422414234185789/250000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 482 35 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 949004786177867577192496578159335636445269244076955939196308429910415079781686456538676221927319693286564187527251904930434118621804313004011370231329177617160176432733083131400318911164468253721536228966628902018129300456663715100654052860264710 (-1879495217159577012609/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 934335128378600490442523926731062921767572845010866329077831642746161794622773201139988963011276726966740371180230652773185347663789086873767786678290383534767512424041467327877402049712254217284087812170732509992211159735702686302447701681279238 (-470702285759916128259/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2087488677216741770609552015025643312083505276352928598102029490344850536084940627753307135624454546010472675672542876088353510600990883755721237424404663577153031141457284060027533400186664563065369330742546969166126230100459334344527753592561794 (-465737715966676979727/125000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 482 35 4 :=
  .split 1 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 482 35 4 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1740474761310191476122692526473029385446026083429821945271177866173093169752871548309879299376807872556269734513255103256180845023008320352686003803167734423157062360759513937683813324851999051488150667737759396222815012799599832720255284548632844 (-935475836579795393601/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2923824595836147998607500155903676402053474778730923772899713664850907862063024944559939346553437754234711441619978940331043201338503076762131775516891586650183393206425538613786410985922395746600405846944102913756786283377280628175535048612544782 (-1859423553189854632827/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2341578941224943523218719862099524129612981658787870984256765740448990454675133590039459028889333112414666594502430465075426399770213954054600441353740397070894067751625725107182639902098681132000168206883756259554698210448908562095559350228877583 (-1883032824350349788103/500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 482 35 4 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 482 35 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 314176107438501471922214454303733784281431053131905034013296099179600481598779772283344572772915881895113011829573230046163622242970516857836622867543146938533256634891768678289921071731531574382600565754659212673541192076267259251283466353262848 (-1870454684566011942471/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 930416654068959933890845306955557591822502077148924647358486395972595788502980581372132313751283704184928280542178462062481678127026359963809636775657325244446735285455272047797689826814957005665429294936021286159609914870708384352231488147198211 (-374001750732982009377/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 698764519096712303237814695381216184624280129183894370998239375608944324911260992795980715860654168966954013558058228785550309197027939907846460401130567652554872013375495700259014377136396097268473081158312604316905778113209021192942204063265030 (-466759025174022504993/125000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 482 35 4 :=
  .leaf (decodeClippedLeaf 16 304518738785181111738937936527023864175212589310186162222883053330633217540081277592936287858402365134063876306042862673128146433762806131553032977313878583702364092758602129047310778217213225692375748058609098266478365720520235055580295091945734 (-469731660241322987511/125000000000000000000:ℚ) true)

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 482 35 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 366139813679277421459864746845420543310909361879471292875343798225390684811270285504671153784869303250499701752705603351368270590348143174857053847355975982887216035421861134706082681065242423626929542419732473769557858736996537956291554175045888 (-1874492877210108290007/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 914794433942251888154286314453234557223786203390665714678490683730836445353536543925918300878478456167830876435972151223353915143178611989268516091830919553071710576481567418073898174182457056485571429342071249004962637786734035779857955484520707 (-1877177434821211512051/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 642767758095162346639154708355647826048250892195324056777802881351007646193451542591179669583118682014686743757898467123625585605687130061907827564653586234359681349724340029173860310122217581427228975399281488001744511480847306414828148545995014 (-117225177467208813033/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 478239112270705720197289412932052025045464429175123126475147625279457101493258957284611308511329343162570039936390567980651340280822758826428015194626702286479099830931498839658053561387114960031756451665914104277249523967957744768098297130590470 (-58832943694291297683/15625000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 482 35 4 :=
  .split 1 false packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 482 35 4 :=
  .split 2 true packedTree5 packedTree8

private theorem packedTree9OK : packedTree9.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 482 35 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1905783069931598314246557651257306885330981297620555127478748134433176191896482114300658374898712343765112526731199205516394048416062054486394515833302488899027444389680845769529668684754856741577590236450413935615481164182157970742195861476778252 (-1882370906573906165841/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1816746948588412711593461251432920737299969415810984657116624136631877224524476759696748808483141700640474429951589179077380004155692614851001029410871388553222104953045957129260068978390557476201970945837393974973620981905730046017594837062959372 (-939921982013148831231/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1587140461465833719236734587590640654052414781000158854838215405717175539264135468552977322531999980373765956481780619959267805994605521649247810328459151350543620031086320797427826175564393064159316507507816807608178432119097865533947076843970828 (-941352034920495610899/250000000000000000000:ℚ) true)))

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 482 35 4 :=
  .split 0 false packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 482 35 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1623073818212132759624467489405248004782584054017527389369315461467163244606333197797284922459263447063523575729114829537520278446155445426023424382896731152466929773213125045655781791768344285478342113317426534070437661264666864537094931011780886 (-1874848194810384735279/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2149931272326513250881763243691822677944925196567832062817649783670973108380975516877535703065656318329929396859983659310838778846040896947426714031249296352192725860921044159621689307482541947101158599560592729109536741240517982139867971465138306 (-376285977924811461423/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2253363402407904024503640201901267400369322405724894138074504600878001748249219960868851859297546800884303533833454780484016954605808840549384783845740487469273908697176546776602993339791959506509606646665123644540055744403542598578473488837673230 (-116422641763939934013/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2391974570102874222769396719628747688773334368948408756581256506962827974880055746836528238383832770401117796715882205049222840079934166408289265587139486497848856847805757523348589169331849809365792509032087810250232171318659019399433532561428750 (-469779362013027838173/125000000000000000000:ℚ) true))))

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 482 35 4 :=
  .split 0 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 482 35 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1388586370571617515980108267367449722897185189351481032223810379860140528074188235279586907010209895139446189329654419307240114805629543401922296861429044668177871611223671772216082488988911079098304332085419379920946648108201444112315365093556486 (-469436353308343603179/125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1114298404329977420432470837258601052964751364608428013837857918019046391934863664967411816854489485293398012848925883679010023189358678496491047233124970720493905149143330542495753118390759137756644563311095845703266205208852624739134445697667334 (-468995153112356993307/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 807433488919463370817044825868598612049840735137478324322497373155974052120714682292661424819716012681000484551940996670674889929669171945817485603825783686066258824943799991718140951945285277795343862459249281759832184767496254443454972995035398 (-935422418697890448867/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1415706591804433979049698460162075742228593889517329571898245747968668091019409354533371852566514368651564454128233116749435762897118662901760083912908998240965779026091833330818286883877723863438638268607112277700748367894504738091632862727852294 (-47067321109841879169/12500000000000000000:ℚ) true))))

private theorem packedTree14OK : packedTree14.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 482 35 4 :=
  .leaf (decodeClippedLeaf 16 1343711779503316295741389230663544740438699679217278627560429824756415205312405059146064858547437730869205420098021140722169336090470326717294013168744613069298554806470637435706731756559546736606632363088786681495526195579206413869028715480883330 (-187388960269607498739/50000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 482 35 4 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 482 35 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1622436111191194664138344592509282636537218900018006893015122501436252855219042490926666550747251216873507667138215813683519990487532545017011318316654163830784163926938993339810285847789339354422476283671590956795801180022326721568973522029793542 (-1878432353826254769483/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2983269788223684014088851590428939531995093871735657527754375882998278741298718806449318087219515081800194755659429221359929851119176100257210294714094664659077654388446058817743127108193462144775702166001513198948959757760349398790124821189050630 (-184966410406472026221/50000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 482 35 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 586277251462402644025951468549999494458090025728478974639215505324137862408236287286114901079525909729347865170275111474793798085039422123405882679703105055991105803806096176090625894481598919321216873824154631646991891167375876987958721257758982 (-469516060337155860597/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1110327575688266169158298886425970262591420802640998551484225411397354372503941408972900735805534485068331548652811890110598807315514331931927950315201807668892662595255813004574994330039271079020104877627669706252239721535610656244694294156779782 (-235382814923093809149/62500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1037578157738183936326606630160771189849485371324064296055694206026305380180573637602443735317442914472318770588114413217359220229277033333082819048917341990375984477868232439928317006237853594650945611488929651397320942628724267557303675375882502 (-939151458264333691107/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1779108742042600739400119637686457730398710625532377930438081100251721275406347184796622752531696153041957353168916255466090469772629486674354971183153366516460542843810123969904316189213030820416372735552698600245154502404486680564367295672545542 (-374343898756857598071/100000000000000000000:ℚ) true)))

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 482 35 4 :=
  .split 1 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 482 35 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2523053694557279283110362364891471800287547010968978948319049008803633818990314122714011300258441336187057788795778685479809010959398781085567849595612032382103430148820508336253105334106260227159572905294266928158143247159477276363157084707045506 (-117068439392219010903/31250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1797540071624610249903747899446098007197858131577728149949840049687272098371169098527986549067484883028052942496300456497826217829257455321782614392542508878655992020890596584111046458348116749869731637762882379283457019677483871171537831480131714 (-468926540244469228257/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2882677190413445347913616292307729258503515253374923310407866116848821200928147244925905816301014355621979118019331182163509431189747767002701812910766097813704660893945553237803994172807627552737402549252024189604436910216116439485010104722006146 (-58775094830571958419/15625000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 482 35 4 :=
  .split 0 true packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 482 35 4 :=
  .split 2 true packedTree16 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 482 35 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2708154962145435474129123474373691516165210385857283084343374226962831152490036812933301674164546454811212694629714270813383025147855167085165348133043461003470727304402473273470928852738893187984452712802845225547607911661552010698746306799223052 (-469016322395152924923/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2441615827754223390329042077717094496379051304556318412184177409662182936264513912747512914483947923467060756501519745335831058118074062898845261838775413624164769042656012775487218387767215324607581835265658785580753057401801009359800247546355982 (-936537408158585901969/250000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 482 35 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2940543495961614194460462971752338762008110260348330176090553396607205387061023729471564085413485841167670867050852959981888128820318052485302616915395390063882899906284771947686646563455440664947886056620153576163861626632848953785829635907289357 (-940650234728140936113/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2240293208523792610477410298779323014364353563285366413931298381922065947616195393240297729056272043604854883003288263334922113270574757015520126034386063236404511532340950870067158652618533136841386714259882105160445821937645075337677697547092236 (-235230540932060042379/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266980830970895186884345554617185931049089524561890634946358141382434371018923226397817080831510132282818676827760875823097873393353341209273321450823205858839768697394695567842160343758388841837508539307008206400084611840864188149898869454307596 (-11758754138753261739/3125000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 482 35 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2325515616315341780816208272950383808683171163318824430225566384479961502842144699631637402216113676916030621379986721404654071048624776615202629479383644025582785740025142739981369687527029823692489543457264417232317201217172043002635298053624078 (-11754927497670729777/3125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2663489241419858296290406560058164729095654405334557500341419242946094752451415069417640815262917940231843610358417769729688537789680134050041090867796099246783621965543604447706075614913838521965018150297350036918143581735738994831192251687026958 (-58641835149253184229/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266173402145094843320402541440092737566938835769413994573051852784260889440055369442555857445152833089476098808608470215103341254660799329089750763572447320019628153992724998294001796061603361054928525764983858137245223381295135150724673626341646 (-58779239338937913381/15625000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 482 35 4 :=
  .split 0 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 482 35 4 :=
  .split 2 true packedTree23 packedTree26

private theorem packedTree27OK : packedTree27.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 482 35 4 :=
  .split 0 false packedTree22 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 482 35 4 :=
  .split 1 false packedTree13 packedTree28

private theorem packedTree29OK : packedTree29.check model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 482 35 4 :=
  .split 2 false packedTree4 packedTree29

private theorem packedTree30OK : packedTree30.check model ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 482 35 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2638432926935605943611316060384169088133267124953074797590606128138709328864873089778992215405986044311167587062432999342813884911594167450200586078768598501485336442632980367980176791662133200517864424235650612036038574488855030277459726010749058 (-18773682507288235479/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3076145461674433820012250154216743733929647343594928410390199379476812859082980895755324279549927301720895843455252827870654201082621698278300760456637556191592530982030220133391444077800684006146174449442511697266495357018641935550203736877768834 (-46679738255919540099/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3149048790942031654968653155222222688824606492975063526608517154367987692823608786342989289831352812660425621188357877058745820647793699962027360596120469765822779079695810933137005057405711711368714185324773471069063996554672073851526750283313282 (-906742769410702707/250000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 482 35 4 :=
  .leaf (decodeClippedLeaf 16 927433629252844258355664308009553650618398917579711374756542094842219625763190421618029961823226291184743243702114293145829182981193856349788030294269955255471709091155180248222270896824229893201439789568529620620966690588190399820983440149561627 (-235382490970556377023/62500000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 482 35 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1373860633729092473279201343215819650665331295850830791665986264952036157034329957856924479739387020588365490215688426591771739312398314072063681778895157120390065879222935593889161461587204766105671436722776122341008947040996065332390255551684870 (-469513439381165469927/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1203385447424007280294591575493871875416568169711010277473194122873337057678481189731753558327854708415503474958621992182657768672356814567385508327749224058407637191645028591630455880502183994589148455195312955809725443350377565029400360087249158 (-470042383801925384853/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1471389591470599984653862176225197969825973927700448701384222998103681738754888850753323003868710232525044295215493481612082195755451707810151439712098446206065433721080187646856158350815202567181337236838366627688626654315942838098855937107988610 (-1882539797662153580259/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 757778113831307323417701569313370919297791060524459741900439455350675700449308766122789264364610724906872699542737383155216349471389999828809771728028330012230889939409406092617495731170005710177244195459392383339660230879926394853252071780430086 (-1882287682849899422031/500000000000000000000:ℚ) true))))

private theorem packedTree33OK : packedTree33.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 482 35 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1472253854700667842192778127685001806152027175888977959495134399215467950998017946983142829965835051684916791872768635309431421892320433184970122089476714100870620251150227786703338676220283283265708145714841575914395482839249555617758423353020546 (-1864228611157608916671/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1560751221315221688699224060157076474501317643593462171093776995739467109840375369818932422294981886884401704730152757892672792515102733271319467515570814460656668117134863852252190231972553249733444191692847377683946438293110815582243937968382221 (-187785840776603495037/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1281664368436418340817699668321752921654284754351064616456494670263562002583118163058770055286196453942788796761870419336819741208456780511648576526411882018768879262910454913994343631989781832630734213071152980275390172270557371867777150499516544 (-940158358379833753281/250000000000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 482 35 4 :=
  .split 0 false packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 482 35 4 :=
  .split 1 false packedTree32 packedTree35

private theorem packedTree36OK : packedTree36.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 482 35 4 :=
  .leaf (decodeClippedLeaf 16 1773401911471448113032840352680200705891635017383962165352388171788249505745206236825813354140172083744451639890697337743537478000775350659381800036285455685217334186244851824131540496699198518203834812042886029155788189697952031512083145796432150 (-374221739316798073647/100000000000000000000:ℚ) true)

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 482 35 4 :=
  .split 0 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 482 35 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 515437959178026667441150552831526218691966923356332435553595965313619483406827771600562744262191159346318891702084928797144708910596019451184102091643610090408981744752269348066255058617939437881217148223734415506004563615894025869009567290863878 (-1875856561286336628327/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1433487425322198629611013504189289487512177507355739206478686817910801909242310876997962652789238049772196872725178709155870745738715998647339762743846872292887383543708068720690046134766303142268907500505617307200884328065234943198061513444167948 (-1873885165328750036889/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1926955656712668969436540727301777523156226260928947904012973700842115052256479582415309552243062295799137897974185197392709498373641609633692622923506140611723965236696359796684319090811626289335779190481897760857397395596040917420319031534788886 (-233454219656036060553/62500000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 482 35 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1156882298018201433983914218928351911972299499882323996239202583753335168227324730083441278430554101573106229661933549940989232902485648693830754521209298945066855087846911135613825951837183666498093123161974789156131336153426362148580041653485830 (-234943198116232342053/62500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 759216399335093033448387635975056946338999064992200713970518746310416929552378029074859478461692376456583121218223165945807486910206339218348401070230162865528243023084924977690439859351487173068495028166011633551892795355576955011746520677470470 (-1879711279235043503487/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 526596568768274190790496113683676497131867436659537873268082908797950733142253686210602394698150159681546680698942334412280855150009754327396358997560786146544287427952161649894316500630720857851049875127851409423659924580466867885025282640318726 (-1881711753208937411673/500000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 482 35 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1920630107333552530145069685838288838935667330298879747047022807302259325094370648104509889618957625406687808839420804608224410953235773398935534682279902044668924472457193169101345880322363372758834030338001750118185577643128660604414608449085726 (-37633390825579650597/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 766348596132068504586663388437483048652470687519811979828615973689062241469461645538653818797487062354298072768423660925664679142548886067841131946254962723025963666118212625915863914604139056119660671184537583190805024425907741167089478496731425 (-940868284514963346429/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2464628291627072697399931385844726399322623341681539027673614200670961836884874623833801454340808420168792336082871298017841344719192150261408093095728985191093201404460675748823137840203989211992021284454411534618623005786779515755394174473638151 (-940181632213069431399/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2973786126555726286273665548869588813921624414264478782709826085852210462593674102016612035203589639886301772693308932403926343681242976867750264231614014689599462629292148091886328155167374896981413637791029038090442278612244418216480012763037958 (-470280238740665013/125000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 482 35 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2152887755319554242941060800146997373846803801050281117388638173040888332990270337283402218548830698465694795956718062995719114699070668083201773100167238127986019361350602668917610912246688715938521367803224435150521831322592467293233963727749376 (-470758400229259133637/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1714245345130516835152815302551959381144998201959162811036450337433829939957972090010242945721877514636332035275175839212845319200085914120614331141587294137292784768053203834835248110665005267368794490264655528261983503227451818120543895193547011 (-1883062166899617921531/500000000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 482 35 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1292700062557491450210629187938449725761536923467670969919178480341397470146826886855375517301982354199317267491717822926414666096861890658666287753877894178099148856993714255525718115504256989388473589226755529428880346326944956610353522477867294 (-470579640607833668991/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2138015504488025575603489501109049510532631126577034782270260737836122830855643666445906418715967995626330215681334919059001381829213487085313979170245064684783845311784257423064251366740592726105294823596002842135010873474550561303488108476694802 (-470763215916367413501/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2944720355830528764461292650683904319288357798289226753517235033246306302850416961845844720263366977264452917829021317698738305592158198230348158039566066550658995637124662421966681018325457243976841572155668759968982650547345095503506926714388743 (-940968553515497675901/250000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 482 35 4 :=
  .split 1 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 482 35 4 :=
  .split 2 false packedTree41 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 482 35 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1876726910524079147613567339398368584653810471718231342136681288948135218485106856978696717380022515663651817388661342320343650589865492158791937850074472359545430645861504965757883723664215067351553427172294542084074929097113253555888355288400128 (-1874942686619933331/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1749286933087212975236165765663399546509379969481473022789399616771719628840048476728111661328126223166656681781648341876046563231379182643150421163845230801320107205919225729023423666622067399081359321525490933443418523608986046167110167159701763 (-23506155952113837327/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1071296978331756498290926810730978995793493801931510933040676850257687362126927443566575103445512624654408966626090790896382786198770804942096853092141311436759882503861829016910704250022992694882147909213952130298251667119344840702028562650231046 (-1876322750308906342269/500000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 482 35 4 :=
  .split 2 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 482 35 4 :=
  .split 1 false packedTree40 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 482 35 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2717334994734314130756526909493808621529854359241527440991619492690882918988469176597610273159030218670211390390185799671406432145725670472244103253936320503225468537949918419221279636880559279297803884120472771297679224788006019080446409982730508 (-932937658891605715119/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1663732452967519742894794503635973298283620280742312693955048466941598986750146628411948114849568363565626535725403607217710633209664358742644896788614684008346237090617329851578666125451723040719927481672840555903790754436784924340458200996925708 (-373806154018522284219/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1507212509227854127465174727264859103087976556949419252328328137514471672989317066968742629956606309155550433495080992827006548987035771643646282084561913848136224715561396054298765269389472841508041975229287000122538152891534602437923674637283596 (-469926847231770556407/125000000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 482 35 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2937206232878751411418941493148746253939979761769996497247827793753374349653434004161193652371815035690863552754226539124211574042286432745883928630547372324989783172250852081842535624321482883783722800229019862980434135046763478259991158689460492 (-375646820380254202893/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2418084196445139164122769729435405004171019434664253210664997010229636249557313469889736168735965725941272017257348622260818080688671787229790541045037354510077993805610480039543233114207584272812405196508329645627838646479775614754085392468086914 (-938769196630405963491/250000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 482 35 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2579972230413381195609839088113142087617952175165655064339648306362073412241240879367116177062131009522771051691942005704659896673705706783405409991504487924538993673448135328997452380297404942954535580271918365965257842429687799387981448670040192 (-938930227347814415901/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1556339626500724402537640782593616195586190297019899636746584521133851135218491411806852012119680849634941643782217419761478675910436018914502501929719150363514452848135113332472091995507157086132035089417589399805422421531496234446123059713061133 (-1882829652023980950213/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1082354239312011222320994991347816120866232352383751757485393151330647875775428429439140727366025490261182179541388260565064410267429884066333242991616633133953325815157930722560208747542859057082518584476555951566423910477670569468283791979286796 (-75315031475657262471/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 889667141569993225962034146543064583153993930130000430142799493342109026234792083255028345431461004151414242081168447614437118351671702996480585005850390849908201696888257168332177248527563503081355898806764020978661562551853689827786989173223693 (-1881201191432572217607/500000000000000000000:ℚ) true)))

private theorem packedTree51OK : packedTree51.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 482 35 4 :=
  .split 2 false packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 482 35 4 :=
  .split 1 false packedTree49 packedTree52

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 482 35 4 :=
  .split 0 false packedTree48 packedTree53

private theorem packedTree54OK : packedTree54.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 482 35 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2404142602471762748741134955629824817429191250333270812120372196918608943746847656324924879741292320039523695924183283227730563106578272363014291038074295798105615261437924908260462676180960269921457729422734054995743696322770224588751384338579586 (-29016054435519392571/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2968094168782390522177669947022238529625476194424836831527354890027484976659640788198163624385589307650384601624571110503880775720435619784549953839454406911261977497381166844953040332976841165954044897392701965665143583034884646190574714929860738 (-938601616197010269087/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2734388207224022605047156790514872147430091638308619546038745534545246544807836126471853446607243176852548465185615703281984942812052019605429937260485476759748692142543057382113413707298858891986168325512132451888567104113977898325579377335054606 (-927749272447806041067/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2661421974617146147461454226276138191874252475099113980287388103257659874944786684841462495335446476468437347718477947941917434675866701107586262097467803529857748884758781398254350904682412899453991370667178568339828643202735931201092995274789134 (-235132060537360568433/62500000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 482 35 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3268819223387585097126569321177536757653092850997546135650277045659411534083203377278891773474884831636733165839741107651594990401883071532501206541316800984068338080580213682229673631398705419848832163142455879526300290772001183550666032649597058 (-941296074829126121637/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2867369773499376546722610533598220070797834588916874357545441859763181140082919789848458612957536400814557788360693369453753964642701585186936648982722271810493412882762303541467309206913977975895659439038096790732855793398311049960296833247334530 (-941406442339222957953/250000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1765721192346574414750202018490776464558711886482799626304298028977327200325060921063231454062437928893546637624147735912905213483500259331104291962558724759401173547672447291608347335816082463662604538808097289178570160194996347905666285824880918 (-235110090222703736859/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1049602437092793831351495657317359302946512263419839692179729249984222032128347976014715393760391235842013206724498991768064943506916222438234468860720170650207434973238165713902291641309928389114774513085363225628833787601751089241816309256233090 (-938457258547551440787/250000000000000000000:ℚ) true))))

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 482 35 4 :=
  .split 1 false packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 482 35 4 :=
  .split 0 true packedTree54 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 482 35 4 :=
  .split 1 false packedTree39 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 482 35 4 :=
  .split 2 true packedTree38 packedTree59

private theorem packedTree60OK : packedTree60.check model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 482 35 4 :=
  .split 2 false packedTree31 packedTree60

private theorem packedTree61OK : packedTree61.check model ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 482 35 4 :=
  .split 1 true packedTree30 packedTree61

private theorem packedTree62OK : packedTree62.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree61OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree62 from rfl]
  exact packedTree62OK

private theorem numeric310Collision95S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision95S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision95S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_95 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 95).1 (representativePattern 95).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 95 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,false],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision95S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,false]]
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
      (representativePattern 95).1 (representativePattern 95).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_95

#print axioms solution
