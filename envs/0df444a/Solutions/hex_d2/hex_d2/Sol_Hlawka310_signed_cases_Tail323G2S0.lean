-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G2S0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:05:59.828509+00:00
-- url     : https://prove2.me/submissions/ed3e2f3b-9c0b-4e1c-99e5-344a2603e02f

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








end HlawkaSchatten.DiagonalCutoff6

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




@[simp] private theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] private theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

@[simp] private theorem dot_signedPair (p : ℝ) (X : Matrix3) (s : Fin 3 → Fin 3 → Bool) (i j : Fin 3) :
    dotForm (signedPairForm s i j) (chartPoint p X)=signedPair X s i j := by
  unfold signedPairForm
  rw [dot_mul_const,dot_pairCoord]
  cases h : s i j <;> simp [h,signedPair,signValue]






end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false





private def tail310Escape (ρ : ℚ) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool)
    (i : Fin 3) : Row 16 :=
  asRow ((fun t => ρ*signedPairForm s i (o i 0) t)-signedPairForm s i (o i 1))

private theorem tail310Escape.sound {p : ℝ} {X : Matrix3} (ρ : ℚ) (o : Fin 3 → Fin 3 → Fin 3)
    (s : Fin 3 → Fin 3 → Bool) (i : Fin 3)
    (bound : (ρ:ℝ)*signedPair X s i (o i 0)≤signedPair X s i (o i 1)) :
    (tail310Escape ρ o s i).eval (chartPoint p X)≤(tail310Escape ρ o s i).bound := by
  simpa only [tail310Escape,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_signedPair,
    Rat.cast_zero] using sub_nonpos.mpr bound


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

private def supportWords : Array ℕ := #[445569534583079580601843333271018419526191704239524005766446202502948699226455512389530611115759795019076102054118213008935680309489124017209008918588844136699420934824832199029403990686027272661840209809913256112994638661211937075805923931360772654878103640988052776376303355448726829072272099745407699566465914152021471768715905029813766365291431508353906867865513239782679066547624175703547339872948958993771240,
  830473956811606658225538791897283698027731867284094284815035885911701854052668442460664215447409293156819502527866577592150029753643986640526598081870782257985379438888348379631877069193491146379304179015988250432239412896547933344185876631544079234497456874314693756551077130323643446785607044100623990802862334054497275981881771196903695243876178924220556146792728435579821847851724794957609654436773967483251213,
  998651710369622135448270885999214948091480708641639322705835449177748672742760503223523768615887116879359257658879647873505236303608952701460538185210381681428244279212337539456058146530633655753109655013567381964866403642190981532284144795167995037392899726370009399857710266786515583897710435880582178297177856565357835408279703324417888286762997345636380817334253545881039899279871141725614493133504369774418973,
  1021302917880980712246326456003877943705274094743481274411010697082831608770193275804062465365502017464934317647343208154561975285424751131548949554698474249387343938772322235988730346713983488837643222902882096842119536382651167396022447194780383384158611326781024843007289147790917499492349099602063014243051154445823972791630318581067742555912509186988915319811501663729861533261633653919525936005361167451127161,
  898957501864255210089485017080486370460097907744464375186150454020262010897465998345059985821762602654798715018550787710653596306763067651661270648235928170373764772369476525138208850901031911632816455626659533836086433799306601052190548447913851372231716974612265684527818615657141030528048716955758412878677027582476799090697046016803079182152417629890650363624804862577439828828938322854637919373138220914427135,
  519791240330328590373722012845526661198424183220267127622699941666015032294853136291620822693316058787946236187276439327227632581358865367360248011878163689967137746720445238618012566074140006347298179220352442178619415394494372651335437617459030757453140873051845901013320681804753859076307438423853241001901490209363366129404946383911153421233372950967769710937495186205471215152352369623305362859062231184139369,
  566640705774997893524750110725231105124624314511580842276520930767964800589936281416240504449791455026597335020739560397044670419151483742647177286307677083528185530844569160305478192571124316467716171177012894153688956864659143999900499766510116078247144658001585983985062872624329398571240992497312115418443087402992421972754886791732106118439361277575671331633575606116778409886247577297853142908639740128950497,
  1057201325860150525197076135780104594681276514463763722479750454823669738571153191361155414556610745096948585091847236832883576194242149948218649798508139067853745967983610874971077414531970306398192568549519053783277883904574180015444975886520012004490324308139024175177027559221406355997682445563992316391075434974841525008087198263829569230338201518577037138026580715508822314649470662011667255949777097902579531,
  1022624067478766319594276352552172339410657182145517109850661166780882751131131408316412702576788412748592663578794284258961002371837853830386435299748753252387239070498017184154690439854374952201762149015283828553997872995443674077871220435520318653843384279553829481588012692055356046029599164449188246765080157470853277404832121690975127905094937483544509781453030806691241474195728183706591203314278017407860693,
  833308777243062864481706725697669667078536799471018753177091796671038039206425113140341296193614728138104736064869367112795273651799488819622748159337590776604578116411097295992272129611140469869608911171002417689583579865329494800805910330368087074175439551717657854402376861666763716559201196610603749042852897040535277184034615133034587742529435562710668518280673325838333233742225201939635442854660227912554642,
  701815242793986296592898137342497974314775420624014277904056257377099763695455526105899278525478621848992777987729358479882643418000795550677545429349533734463074010333392120659279105306248966628550689931387340000679502932511983118466280967597050744410521372729152843532834628736180897408525538110691225600168871478505165865124789926750344413932807433848510209224636351221720291773091253130643824824779611513719028,
  1058480682366761970373755414226110467131329409310615836145842719692201079560153333175097968317906973937339267220387460928425521837725530625841779987831220702027022875450172234491984390233663902867238691822192347787881462792218018080232914446288031241415761165196996913630039356955101470769543225824662204766615734437108060552393597032815061675403470773730878385541562058510064102881382834117691617203894077897164065,
  1112799324993971268592520789284287065054459063076652784683033934170031522775890204539543858963889379992274380264656194265718153707977409033327748281180453066917808153242255537290203902683250087289084686313906886745968128605889412155743058434406901156317222079576010134910544123329907846486913226460572016507669910909165126749958715033378488579264307412039366416734040465685497023279904143214249933820473712611552205,
  1046760762410867459831130802412629798066942994649480170422590982981375125603986304320266778178101647822323522958398014834858997719219690245425389902240527317640392208004290753148752463111876685046367000722309582814773045547368751652949494722563710840556907771727452090612720683164202897141602104154358727666591523115143163870919782709297724776324692063723203637903509097436638371213132960835814302623085136532353402,
  688213459236040459759381178236598017964975672595750278070652814399905118205021215431508696652868916772862109355011792175775536279014836676818702372306177362587822615993039154680884619191313769511178182125298224448746004691990781422742334638963477418640153931873766172090149356642842734808280394296983982988487792228952972094077283139279083111080205666924028836036947352793022767293244244690691585705013662803333945,
  614537142296585914974494486236744761045376511734724868789617280629176772026217285516661912312621878099126341515057413407042038957347937279527152787509901204080727097440365240897718332939185697292528210178967026261906616698692752588543767031928194454630647549644097727851845139193531326960305576529360910456979868815735642226052414437160775156537441858946804195559245800847728534248602904060993647384492405844962683,
  1161199746502340018099577702530286538361037850849743556569601451870784621145667999115879078696055313182381259477391436366674080224688861787762324705594045430722474169568782832516480896800739297205732886011953996147917733497035570185937391523645662194484743187947206581568289598721238642729886109253725804353801475412177592462566232486567270505357169890420464051693290914141496602109158569005892496890523118231475618,
  613819717265365542897726370561355663613030123654369186692283764960412807776429513656695655615967003201539282276445534256441320767682135083183383354310385572427529145328342680765361455903445410543759747985401409756014965786627043195119377554485199705095309948960955156030850734545676362384908418544559159558053862112590240531136893293455442255929129666848236938639405577146850102602392723194513797929839271703092409,
  1046565685735294353927542163858848852612410337499081321937748215461030756433384058562792627449106552616097379785779324531480734229674339101525393783497228385508911207805402273852569348264081521223615370897642969695688057869348131600275881853316179528217799954635987565863051084280813804103297451122139081075615954807289132631154627349632616884408033206876761785215558550273179143173846387698492765107781583095240977,
  674483866483844972502491452877992218580195083439597301653082915468287376117164036786205544579540148500671778079764112788787468527575126469413326952559044802553871828752919290247588006621728841562025755926490063738135230018849792484568066866980567766502559300269456365433743687003807126534499469420456820175753247978176236120332337463664482089517606571813397869523980550638566812324767548929480720351259520512124296,
  1180224903036969889127237489000506721953270546570599229823920758536667610060792913967955187132238978034499702144376080861257633018435660867088009373814725871225428955534918805783757523653515276126518669504158474835331170805892174785595585743784145657698866652788932340450765435328442829750528476421049567740800293275399929073852418737443701400399637388911359749586407049057365386380789976379008411534772164868997571,
  620293647655731520636685649294390489879789999852463809378083822072966207798581524892772816257741106572280184077450158350181598947486575148955877962053692129770156506123295107828706527159680292546557998963041161158963793183127803349709436950654812651758403697719548543928648938557838011536281583045374316519305033017304881577381495045597134384570228989233383425986055012387266294976945847589181495760164425756948141,
  1184432511376603793729163170660908849413327688106586533460249211467935386999506529722546076102082873193615969242979057049148854785684933451417827884293069359674939027830297263301569577815770278949655402939184680096874728294019627515317093854235162261588074726893857429668184885011446530620159337102037317295637742862957535255616369215209647917445060402520811450709237886425565165221786080143920433099346697414871089,
  990489731175762700284795313676403542682441233680781315636688073191207549452264483858302153453429483308609018307662175311538281937874512299954371996722182708771456653409806446147187056419762079251383573698038102330169793621804777671445525817116646742574157760334549281201771401972148733268282071537145869039348750576662780422623156145473108366880036241240406489373845021834893903353304575701671874393377417981216393,
  1087651766372403471947955061257781373325909727999010583489411393246286791018276891858160088964655623001013620228336727869339791369283375100407715258927702241335460410522176633399714081851216186290734407791678956694629066823936361259607621103913079565072332054034850324275252710691507797607176823655353178861777893944247747953437116442008718465445972755549554100112003629873388804079168261449705190341007290359932309,
  1181743430909615244962487026857504191209920829780245119465227670976018917118974815998235508101702478740616316083307483940233285535562826007019911802106494753600889049726258446037562366095037073631076173990955197932352161224770627123394726440645169389430778583595362795898449714441231282500031054547964021147560504544200430505246941855535391591217357210280988268780799799146588108047381797787863116517143922173352888,
  1185090058931278566670188935943827416412766193058584985772982039277919374048915175544540138205281190518999759007492555632319918811072233672561226991296537143659527820765701214150207936498471988144794082575906650856076728227733558820316582980031887943232869000311610964801465873077463950557765099653920055212263650047866935471823652907130644762054794161464525761531189945209208463255963720896121774988163343431029845,
  642446358540111063694592513948644346624518534630407868833549093564993696907661961520246992316927424495084836703071982701965916553466650240625112711014055416874447823487008601691216246853255883911779401118866569732264778507921590051830495482542893867457818668254305467461010004552098392116985369503977262125017058248776835333737972075326352551024310511825540201511193867472097898842027544395178669173787480530241841,
  874442657253624533407284374383803143542353184019226458092089057786037390699628441064545084841336333280614408582655127391996124252381312025831715896175105547402962128612792057986769417452749196674245115089056499553685744837525821801011469994204991287234641492275987965421355094305706734879365222984653957643450105569047547202957615338589190254184304614906561970234104017985678660726111978540415521093086963422906932,
  1176548440893149520547519442291773714460964325268819112723637391729346668161340095165862087698942791877990341748645802296498877868091977874600231633605974397416356148622221007834304252285908816643367112929099158462603970048384753958530467519246927537309398220011014007223413318646926397013783980426730295120157691130952799577955059629396059659271682874610927389953018940080837456823843183252680600900588205668767248,
  754043766810144386004212155028496775483398670315920590595235440039299381915907788427088465419394494058949925854028038931905258546121864772715704183085228884721969668370387887074417516510462528380947971797256226836553644411643409083630107133832861598050262014798236900646156146649281686515318863463580052159993399405570656903829529609021094291321882882676797726747788446296192864257372771090336360635910876765184215,
  838548422514464463654058574279638650361158125645075480717896076488918598679902542332074188873713644271760863750710375400223394638393966014192024256618819803411959511833273061293702576861979412788351411634818217033198559138708109581587964251923658081582469578943323587490057375909251052215720408495267950251410129558105089926082816513287830870284395143885174203899104416404279140854351156768267861534421117892705311,
  1136413851693709627523324493137342971229541042306169299742223948009005616203593377403482104780287205595447562490281696303861100467084983202163114829882900993363889771637749672323626576045983583005145326473802855860211757160069335555427290660287455588416579534118996383977851366532771652123435737538475950690802109192328148423909585595877251282982498301314235555792227925283451004807095777801048423773762931412061440,
  1029034223874748367544081191888943238961495862992736115653400707934440411391646565476234847915358211937979120960511401685292249465442793983751757196912942402807646844887926333797327901615270046509191471396886701679254312552536853440631150359499637129205541622544671357113676345251577507780343318333253579352088223034183892427095902306924191404176116086018916378512103380608083019321154292880648296265128353798404794,
  851716684517098187292543637087892916645954667057877382680684815685366133702672822586579497229467044986845061087713891761669577576782975119539444914397363638983383833009588343152075950701243874532437143757207254796571944386839094658505892715127170131187068122845321374122706456524582134705021294915968593644215985247078768854251309216541949597384384668929658597271394377642532822436019249812164293025114716502563457,
  52116465230039179742086423551375857281344820001674661316479655130906567211328173524937417156877198144550732921970188924068129965218170539618777334778135225825110581576068916927747556413639440799961750169687681067473158941471981349039]

private def model : ClippedChartReplay 64 569 43 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 569 43 4 :=
  .split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3267859706529466282245717051055000969626839298125923699930500906480812591325704960081631331039016688299744554461058220095492911359254032765999962082958570611220907361860273494149686405634457162024125922857311704902643553427214112048585643986419968 (-376381358418525837/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267859706529466282245717051055000969626839298125923699930500906480812591325704960081631331039016688299744554461058220095492911359254032765999962082958570611110693479758294380587430009703316791990395905561244979961056448443769544840463950186184960 (-1881906786567077193/500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3256102147752171235403715469901668806517386410713292578709002858889094315014104426967100645764176105212648877608051288676576769638148372328855744569787231361687610474682306351454211195674919278477398323907614962258593292612156151371390290495439104 (-234391977244242327/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256102147752171235403715469901668806517386410713292578709002858889094315014104426967100645764176105212648877608051288676576769638148372328855218685403968875550891469192590041884402264713700930918128521552507658077613525804250784330932370511134976 (-1875135814640388927/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3223417103818077200779282667781708193295184388609892985625281196233139926081634632251434701087977385113621547525153009695301251454071476395789958599422476519245590971354578883225684842588521881905675371331189595737927183291931945789582692050698496 (-1856313016691796501/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3233652193409370832465561514892943163263250355803000648533097888047826201418991073736371912529434750842287376729473199590462381233731173319271870998657242117753259407262337670581718045794165227883812568170884077335185189251526968917749611624300800 (-186220721762008731/50000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3250849862180503701360362259797318753339172264907704207741952878948602463661389386770874752980323502609538522615127238764391891753344540461055473683825269692030678056656832238400197154561140151649113484448483799313430373061917522002319334916046976 (-117006941076985989/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250849862180503701360362259797318753339172264907704207741952878948602463661389386770874752980323502609538522615127238764391891753344540461055473683825269692752297875760958710088264772942857416434169511367363642042585882885375899816613203646955648 (-468027766975970151/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267612781619998710289659355481571381491516262520259930142713612210199576393807475184643779710689890971424092506443154151624732058320194096572135563761076811312662812951471544075261738063436200529111916246913968702455354224134619409429674272796800 (-188176455514894143/50000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3264967064565234192341537143000694371115720871841911709822652414232843504972793816375257648491159581784447837349616758817089444585255550647082821956332836814437586961931374187762301295246048793120926329296250061735755227094950309891990067507101824 (-11751505972026417/3125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260353423704034096914871261544234048892833233739742476508060664778539332445424285566181296747361131621083927515965972527352028010457738810203797369343437299981271551892432021446206099959088667655510840662086214340693967145888652218386172920889606 (-1877584042376560671/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3221969545606720143300429019708172211685355014382466604100621997313021977521250286792163111823409902846603859665666419296381309591779564236463959435401855815759283052758850944734358463608582156236327672850944708359635435522747110591646456687984903 (-57983731404128481627/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3223249622049314013519264943171798421224276227018427248812818277188731358906509634791330900519074986104322108508208215572809513370563350221970787851859151375473054471569728047664530198858029703747616089047684109238289648274260864730541985403666695 (-464054144926593453/125000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3207360993908467086911635595296175754714314224019966299901508356183934943901395499719845831991375712089061872719024678553576236489067374364231720556852238322895413854753314957918303692029315991555836364534673901868770850525759812856142304936304770 (-230883318941367219/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267301703118546275817843307603398670102560726428591326249259976990228310400042411851692851393264723221254322346522599434332268004513317308544889823598382219029235774580082792176085719808029129387544404460478108078282125191897693731104758301622538 (-940792720669409613/250000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3232261495649213862356984273505117796975040653972556895133638066930909077481794116663962869524914199131157823397531457329240967478693838264609546401357087553447362071939235550274636379072370854484386543310989158280758556077541864796055046468923521 (-1861406348794774737/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262969056553057286909704911391734706821970741120471056853338827864512463272424502108444676751115258809815838663589921852331074598189214478726494412195625514474829624179771587984781155732132276863217137690507951321034040262011505403423152456761608 (-1879090319127026703/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3242410890836272627982247919660388971150937998169543083911229409257896068243204263477159716799500346107385366395484679604003092865575728655086259510961460480859673094357630116372479327073604824246893742022767929873993542241432622159143378091933957 (-1867251206889829011/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3218960578046952138195454257767484214054902021135805688756009810574004082641218001384758424467909312174687525925065176876112504006913059952368185757391766549685430316528485566837389401713610068750342669668219378145106149828543964397715486003482754 (-1853746569597192807/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3250847413768954345085556623089398933409607753790469563343077760307553132041451247914102766326691234910051928520841154910635208352315313647745653790518430823221626979469490472100745329196160666846184484266571438425037812020685266947840772320743683 (-374421946235248413/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2912775331263827060945742811200197452704434812715155282000027805244800782312050187892618022172848269783155968706218543536016490720500916281887982696392669752556128052118480139567964904503643283179351003126222306687957922032387562122386843669266692 (-941427110578394655207/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2567593452322710226269653169889200388469974221778768068601353296952029602921090275708885326188100980560455774772226759850844792863438013862779952621465841844594935629599020640113597748693011385482299512546121102890389364914165109376232552108646530 (-940749260408347669281/250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3180618817837677303310592296335410685711769927528039767336820123212576488541367322266612633051211960476158923121761321880714242246631240195052444284425687958188158185773135149279398361150274466384324180872941784179908657954639802497751662955757834 (-915833113865898039/250000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3213165526519220183683141814512264676294223784133032530706123061095901571714998755894939277797780558643050956945900656620750146834956176175955952012824644639878258879851964496720660755492036136263360616082397543787641243204976864918648360548598021 (-925204645734645747/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3151063807600398050409071211336009673118219639114286541958874292143691521800575257473007397551924571809772474811128760774365757051290650922113545189382921567156578745603878511990162064380074209582789089328133706735914571964973785401217075574345857 (-453661489209641217/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3114933379771289845621785300411569262699673228308735612990713208510154108843605528961358136787115019466391559993610744896168284439491433234119670646727384447372453997454515175363248087761752200414994590516652975236027165530591951602289096060903553 (-941344563080814406251/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2551434977972782994999221865181235955277600297054233929193825968418215286868593917911908995406968509759445818038465580362230241734443579424470397679293527378776699125334766653895146977050898229019523224362171145035536797338650767548515294771310722 (-374464981248337501017/100000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3259468322928863641328500270920106819630267088145710319621120177197172831296590574504181732019290609299427400241779675119016914755215937154267177505519383665784847809175675408147276099449324783484161384201711136549564270513351323421977718426599690 (-1877074350175217757/500000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3265239437326658529080812008430508809202714102454560936922950036340164348582415198370404790651830923153856613142758016919902489383303613264224224662984904835998123102027981745529819817968600200680664539429029713781166769165413468227876190903238923 (-23504972600549259/6250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3240560490784217401542576957143274472163840749719400436549780501015421175827394759399785952364627787152304248946458663409516607197347200112282490624164544937401428964615437437005747176199031098065071702730934668839294630895175312273695932132786447 (-46654640961935081499/12500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3229484085309399604394860804284723670980791779245560723183671491243097455640254557493862005159456518476945063681936201753069259160662133106894604457029003853805139873813360334536860044510163538534106180710331109078049255157655179154117375832260881 (-464951717204125299/125000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3230353271409497846520155507834097845987716671868559393957600512627690781470355571129123719950208857787089426181538683651697604567937951414015294509117273576363608676379375351503221565007893281195799103899724059209531763105640774727547768723108115 (-930153730866365972919/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2599377949651326527346497396126089585833285707284069047417485264259468304337135395966135269996698289690647368504944817517267422076172900475720206414858951354232522728579512688886412626789198853593317101164157326871355691848023969284685923166331156 (-1880481784450511511759/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2406907197721337978381588623143915043704363067334742641606766223002916063139353689009194222256325683240029470888042498274369591247472429009756361448908659191183762442802394833313425671119355994321192087386212583795993425228085628304022802748227857 (-117184076100932382087/31250000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3219999616186568951103469270284551390138748608064608980257100969272519900690866636967358241576083430489668307512767875925129066316887115053665481556177987431645700712830189469598148720744222171989017577112310180841471832273227874306831004472992015 (-37086898391360236803/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3138753689220841238880781456786818479734247638056138271609853834609574218220231176687756500292774423865846423569851187422290174175538519635638767145903622721221698817749125422536445953588679260065717456173153977424637412044562975409959430749597969 (-116989712725881381639/31250000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269270434379854105989431473233679703526985299973802695737497771374421829664836943611040379697634937811461531091283222910531174080749287519858716729150787594847484749666805819913893238853020293950466207906483651994833048633823526971250901693055253 (-47067979850731264089/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250316863823706870488036360599531923846517944373381325219133666046634938412744258649913272512028403342909026960072361596735904389623222723304377898596672106771405129490616118824057579305331311206515310573191045450007427534378590012348222047944982 (-187180412086359108849/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3188797293821192255146153357593502805074665102902193605730008795237230690055610790182088533497112867255527071519306153595834317905883953976363385423167882884837171209918036531146088048270900589294687441869771029840380203858230126005473633829027969 (-934646234476848897/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2832275153990394572374826500752238409916051619092654101426190995477476803985240975213425616587354664351099278517464716156971988962475218883428568046805279418184901904299804166753640609858111709692053579216268033295978764440916334488864134000443673 (-1873743002730388526661/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1900457826905139643959431591071086642919651818180154481146187520666104967717189319975068546447531630753301756552760695634333741684826478764684499715645403779751275452121749986549687897936050187293143697679246152615484129637583828017551893317968155 (-470732664161000961801/125000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3154454362704860324167401769006620113586222450147041848263210795102315609483682501169595222552534793147109573914536797233776418998883345732697173830161422584810787997994981698016846978554249347723155948082042822433437293777596635150564508348625027 (-117656253743950353327/31250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2234463045732563006361105717174315226422530840200268429506909485402560587090605035384905603989732291313717304783658621460493665440679983867145741539853641472362664682117931562657770074297596541424586935640772674546693888037166009696434185628074115 (-932378713830788282997/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1453052030841552421461293696667687545786983724337974014329317316021358916225787704134413811736480558809157100709602669521844878331192017055363006520380209155393536722675467320342020947144053619259427190682349895829878906762414566733594302272422169 (-373328574853583902161/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2809542069503510840032310892494022614779715620673123066438180284014934957481874766136273911707023438175962782715178524002977929436117039313917267978945662718305173944019284264067611734969488699067977532704713283104161149011736809441276000915746947 (-468568688745968673/125000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2946975030304508969979763225723784766706592069316748083977767077858455218218094458316188778684947904351918655773127503693212448668353709413135187109583066377044519139941660649318369115433818104099608269965752221588174533925040270875639621636968736 (-373663935057312981423/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1828206426283012935517712878816650827829365965247824718466698784047168130101282867178493726089825874416287952703849479873047984905713462861620870970269319454093348755268879116468956805053770008835496938951924558636287254893360319080455066066702625 (-940111543628443786251/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2207962220527925266445588377795758473550737291579085417465706208001728224596473503078614493041453193955165788997682172977146180349382102288360770479804569701763106825379730378736380608464416957859291931723759891327541486134492667213175565639209243 (-1871579936882332342617/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1267395625004928372892511017248262031705326296255854017531755269872566977471103034387088018226542223174620106341434148420282096892022927126698486697609754494798778694304450272178327901402149584031716903548761256916665023507213554474076573561827618 (-1871977624638472293159/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2867804653065671101217258659064991770758088635820023388317714902627837355270558051843774014532239671143906348937562610914488276914833470593316426915916638945546183525956517304285658301044429501505228270430389212831862038836997445706751896943661187 (-938161335141984537/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2267597842030768899981427746211579187012371251809109049691871924213187273664153073769265016900627744850188213024142244865474409859905124231738994087733536198316072883001857139321386835545764245780343950295972188538514021856553856298990412901503107 (-467301011824505635341/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1543374297562342317444077824479752370739517204185279236930323056962621438400180410649867686864797893607682880097352018518368440094911696546558201314533263236026755515271786491778513456672780941405036103196474361611521391114062768932754777050145051 (-465253332952509326313/125000000000000000000:ℚ) true)))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3222230978656966096081953971047032520312055538719968593433940267620106061456757405603031779759016805819404481984386800279725349977521209209152825287165333385578874428793675867860049005965362684035545952349998243935863950409637828394578368996983068 (-231953743915290648099/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3037121923036327682299672347158301040384109947324540437333433244765654992655483691461035574606220568657829246839696382086900536622879955806537887216732807311090945501906575264702564370132301250449000776388311986308665714633293788000707918699225369 (-937017427032643682229/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2758657748099057779856375225184083007294744128079659492130029917640445143474745584707186419434618676334551445267011811966023981368362228153430828419326799731715888755919648321231872187996704984380600594798218589532573690260868323612546808075186307 (-46271574698597943/12500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3239475870514687376265173269032996241750871910972556953495743137477831197874298505594452054238311239306081947228736239880924038722670371848686391227820315260428892715688366837063751101018062836775672654054892289611916256319662234181735423004324119 (-932780518200151695171/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3107445381891685178779280408849079161317096088327945616173357164140381719642240410877067672127545800998936106604962161363810639216625955565724967467076391606927820476196527574310024237660151119574157352759368437278500621071243193777998826319872288 (-232638055551919342209/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2827063032786912745114846892942352601075106110045320440148776395058589642676164025157550363618514618999077581780136177588569207465752846199752262316922890464777112902508374361281747683409295496670256796050773777990009925274243991490799737086304539 (-18699321970386060663/5000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3192254242553738386082337859374356997378960746504211592827513573610822060066150529103889482715376571721756507521127795470576116410741665290388289857584839271275693462764839104622900547800759304547556214423505677090349267613517849102618947412291715 (-939038602697493000423/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3217494396279659984365725680221957175185209113319713241828763772377891446723598005299034804184786540050587127509106997180107272428877552913143025061489407631710509191931475263420935008794315605385514805416528234395847374188199608767892245544403075 (-37058044469982805071/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1752921131187788984999389647503908243283371027472914028290861073233072191997667168915626057024103264540671759227789666191455552860901962400328597026089247555889370486343969875025493261268657464452845648346692321606399467514468698821354750722027801 (-1862271464176744870809/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2702313833596095512685066587794980031297071738454967179134888369154665466691743786939934276419586679301047250385398211050144304231117797139692818374757200609412651748552892458850202029293616176566508688129076939967290671652111350504800074046869635 (-1857545763121386789/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269273716293208076666057645240576303026906248653355242827762152767617794177870891177193727714465300214750418039226893498753819540038398433447030830226222553760927582609331287994535682984606721978697881457103134514872626496268540873184970073542935 (-941360533830979470993/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3077287333099132495249161882370840810743748724681147990881829152993305883636226030733554499642841912942402101748434835685111697809526872321315803628336314783206001430543246844612743134785843749116375153625841323645604174099385798858753300926243105 (-938261153827628221461/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1753028105934960518401514307892771359564089741784676999156097443599789263978846362233736487310416206506023833142610510559793258490828409420526587473701314779766566653623741777888583688393652613453629141192972065832802117583900405954081223502270754 (-14994289086018303753/4000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255019350767838153417169575030287237983982978973599613592214161828782875120270754123487508319533394239807752326212635583615291227486019601465356567928799287982539089514834611859753477545161107921016979365574145428687567501508542418161920759759139 (-234314035605057599259/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3215220499170322078520196255983378979855639238418559836930501887781275775049495242361523980380690112486478593904189706262411572037590494412694848230533832765085782829658149979098041247709122615583590588531676686410755301212361649481532762154475812 (-930725445464900667843/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1516557861690192069680677261521113518848913745980799933963657047777797240931926929149003940117126933306130746658634777649175655390527819363429186147578018734494521965066232555428844093501780314450975130296251890840609315381863259611981359986635044 (-233822365896887531757/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1526438634873945308568087330790620421392660317938519696301980977732547371181321132410661481637458477499871540199125645560548062333288962208578489876204855956177317595210227638312487555588536733637172445066083133434950442419686759062775957101068582 (-375109813915825426119/100000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3264597719078288016448635568962734002995847884175485269432272919830877533954198157299541655373831802432682232568007768877034133397952342292209501305115877654818941245272208122819789494255679854466197389301803425833934697685189420650101283193118995 (-94001412344080193199/25000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3146856941666535270561992319328429071805099327456576333238375029701425973010374537201917319235337211874961319150390296443589656063238209167974946074503588299733926124085893610528700761964259618189261529079187305771051848270917742659723238484582529 (-940392973978956971691/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1555375473288819966364275638327576867798649337165093040844970053734798951594818115748556207720667099931418982887747549378070268779929324457959830521586989869035065624351990194330405237772639075557142113310031016514162368652885486731178104124268836 (-469691481344467453449/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1461909159622133149032156941925149956151731143400692097584575257280393737283742691226543700411981404565389353894510782523567094281729911239212619672183132203262729188691549654945413509882369306554687172545661333862662078430470384166268390480744743 (-116834664141659160327/31250000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2563858400503837029105393759709762102407383094550650018487223532883693622514258953086449488070006503384620796582206658279868238089289230066026310978759084653286648783794383685075757811059737285933958759214916758983471782631707276761535765513060643 (-376201894611564135969/100000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1958698036153245753568428041345953631115218677921432045223409921195786771586600046108434247410932237697272144072682116963426635748122739164686930932846470480706709585573130855990103436940141240754645690136467361094156517694703696931872175829696804 (-1876140626825490214983/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2304593054028573238598447390923402956702846061863457412626715867779350351424584017669294955944926253537592361644975169245196079733113339291149369222425395403368253540197605412295628354394180340529040023503012304298890699119707937898907042000855332 (-469821808623497943531/125000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2135744003696375446285671054196459836514197366485833893588990500471063187868155523046646705230910252123166158019482487470685482529706248593235538769270135079730527855927665116994133957226269951438041764610354983838843765296769580308013553143341347 (-470010828169255902687/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1458630997026568911738224591380790166711892894078323752377044108763086452830782792771770890020296226058161942973237754755796732599293557795385396746885300502661647529507914038778213629400100490643015794589185642847031212396517810090220736064577827 (-117284043879579873099/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 957388694309164483458325678138380377574384083538819146400774551599324661722951106292033160377560046932720466214371040862337335678315933765230505181809811923031545354884267135103095596032570404599876999971685917922728702344047353672245870695780644 (-941198401427775545091/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 886362619479873846426844418987149389540471411503892492189819400412173198183217996449068596731953741435743131939536532371808062201503070423289739629333982920311346606937424613314835251251584645633658314725372179433412539790379412223647588260089986 (-234671192868220300293/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1245407144145359657300207144936700141830215446257025347244422190007577118144651152757091281546195805558020024523690938403566678218533909642025257812031006020386606999708626658339229399895766646593588533771747636766903031574211227831974490974949670 (-469175824465645780971/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 694048227278950444361940356689014470406860051383408392148144573004303004074887713601790552804361238159935067051207703501493152613380088233080895085866973488329461334487363398876322781868992066635007687313476343847471553084518695363408673386463526 (-1865600400519959242641/500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3090877085123449434811500538866673011877877984967590088769368692516224420543448030432334804188942853948924135733476768953179062711088864870971604675330171170854609101264792101706340981160304380787529084453420712629401084703344822809916906298298664 (-116133549072091765953/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242376300511402417272392852335293410499361822885591044812811952219733509983377481958173444700743060251244563284468574000595671165565793682279928903795672041146459037537790575470034745834171560836526255166522075628120085723662253845179667225215106 (-233403917014360094109/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2661770378371264111249079924706400316475842345401069052009125307688361936782852620011523706494178030330468675410531518662924718578588963512585979536455638377644047884162757322298968739256918951870164482787849855062930958088590696499004102096420993 (-370305235806883736211/100000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3225983039122030048773393982233529748157601740982275863392173449202470819709854090661200537939709186961523934742384904412758725542423167176729057823165616283079754056425576370222970142242623952516249758378210403153278483523250337927079352668246312 (-464447668296099667089/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2907487491630827697566624430353710737231015159963221014794479574143781633564535375117237678875059991218539206078493331532151398399100242337843409472320444920907214076684337905600483675818798845240027956609655012904547590824186487232925557080314152 (-938862904970264917401/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2676960245484021126969650886930292703703943844246585596553680131888582804555368281650570812210894754757291722998701473058384764830204634055681495150166222568488452197445505890347329000106392032400324539867668294027438898183748612457416229035520130 (-937344486919900273449/250000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2148767781948770396489946873139156975010375098111985990231805413060949740435342676462122306692517010397852926299975081247228849863983112229103916274503487116384652973249901941139635448449917238429104099387042678318549433167371406195489377112838440 (-1881520623464659631967/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1730376756718741628557065747724718124932434396501472075630810267046298140419554082975761925325313699511550764956848726459364617535938516481780359766457613634818730301604028457468038531574714018994715252663743457902857306524233582106542485045620866 (-470108051491327516437/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2818022247093182373028363468372130342683060518076800347078275425621620208467027364159793412669409718764865149061206874865917305111861473062041113892316506665638433962975707087050283594100511319684814100155692724715535534380409349479892696857891112 (-187935371730769013403/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2391079519399917265259053862622459541831708564221135986228599978996389131640445229309693877235955811084846598705011490599174139625935190679447148141949701380642307491292567185561221686712020162084826516073470681094105138501925177106438277092180259 (-468455413113316545729/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1424479094104965948986453766928629799571946433255803516269582815565720978094430744411240334058337760527887483576029202005694304257417958904570053202748475483789380430940734096452276762408522689295101503830080911723015028739907645087452067253334308 (-466881666417201414573/125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1158242494821714507273815682355637817187278501055527996288397627832428669563289380494814646208767142010143930078384491068185166598133767784999424063298592032243412760535837683271825507742376560466255916465882066340951099282641283504455978690683010 (-940869395180658220959/250000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2945336782508530559136463666676875485994711963057273092868955091245991962251294130366992468971713941972845703832635604094754308296194803068941084207102803228743371344408108002266227746668588933479679433866301106403846932658524789389448337160044815 (-188114368403496843/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2431902041447537239319061468067980480396362029102638849816344675613106126910642446749466910826015421886319715556682886291969935892654374345002004456508040978545055620381668553573535050295620249107089808719741321412291678449307267138727295137513743 (-46484100054191751/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2512382657475504774430279765282630214658336453608036189134951719561455857528471922327068425663903697143148227540389380530476211844059605843958745586807252994124310908486863232670040562802033915076615907201974002082743665989007079255901142856323203 (-1855885069186098693/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2906573713184209650941302166800684557452188629279495728327336952394049927883293705480229290373667044057813420469174701628783710434627089812027484334760926908810010212138746240011507975825122108939893514907402613046006861912932249266163520922091795 (-1867648704585883527/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2697576183294602928610105359239956992819205867802276819260587206597037372931855021028490533948692721510397746490772142245255407292600776167705422301090252556181238755208501801117155468934327074780771398505214150588434273181659759450324758754656532 (-373326685702464291/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1072833434719907950683677016413688726162757681871938702624538156906285501297857387293675460764996145371733770715814528595061350623679620232474584087993256917367292904437487265305099143222042377244929428368583457686271960353125875260986196758962473 (-935300755321644570561/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2165502179998406031319388006819295608294433316284929298014447855398215232777742165243900711396007129028676905881970304609234400897399977915427473609630302117261674806097586721316934772785626606512286629487097826916895062060860881852309669461000465 (-1863555838390769949/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2211300265018729088591736487264796744908067963483147815719618240643447837374122348948613830006763459073201453788759836073457929107092305537660435516358049758361949228917674180686174190263693975944536534771514080465609356963619981700406779817668904 (-936680788602534774381/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1346002659211912803019382439255228096479804927279414107292710002875033589959976882624890477466776943963584920987944372840405102121437907320461593372718027416213092726031228422224470810622783016736192630973571429160814430698182624552468552817418534 (-939501478037250884301/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1808163651197413850451621378807744352645163710393761389845227071971301733620171014403690114191250064602527406287828230530208372144213207096651367871809278740765355904164192728295371499956399405447347809630159671945358369530109569133894314716201233 (-1827668864788238763/500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2428233200928227861662104728292622742542736059229647079035891353744990754452657793520624083978425918787236250385759699052154957334280108429433839534079370196599252174813107026334144212457217303114676369575839645959242678899762519615344676958011667 (-927949004590677609/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2430742562297226262918135222383193313827913946404329150350290701971907525840245169474709082320718285109452174090397846218745000062886995116423169156121388219995525458478890432651929743554020331879279826763298666563273922778615647258932866620154132 (-470473371635187500067/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1832064523805718534726956316120630858187784795014584232271817038286457651838539981520769253268113847988430387554787334516319490982845612893110568542180169977526098223324402279785823537532435626293768483158717278288210579396875204668854174522179857 (-457332244461703797/125000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2600280866527560108142458682228658837943456583366675217171429028841881025561893339082787148327208129438293389507638102303449565838341010979024032202611891456052370214006850604798283731563734662588338736235752184981827278248930021147714939242938643 (-117033914848348950621/31250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2256040532061911601144525439657398347694780177496486956324988603305284853083230275662783094713229853631699506571172239121369068675805826756155176153938311855611365943127469530321316027275440247941942292574150729204886551807239587128776900205592705 (-937545007463181310263/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 603861586929848062294637968591168662068173501847057073631042767872172229572858153820849479187191828941122562430742637273759748192097727809599231113597408564018569629893311689201212267296061818751255776060908408697292807883739239221159854435606825 (-465230222574243519/125000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1384916019330287623421942145609762764414942894817038315161900019395886912582284220759255208403966650026858614678641753909449168367132015492996422647404238068084403104048887521072867543228704066817906646927012869407021540510925561191225374166384913 (-115360397898328489929/31250000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤569) (j : Fin n) :
    Fin 569 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough569 : ∀ j : Fin 57,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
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
  by_cases h569 : j.val<569
  · let offset : Fin 57 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough569 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 569 43 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3267859706529466282245717051055000969626839298125923699930500906480812591325704960081631331039016688299744554461058220095492911359254032765999962082958570611220907361860273494149686405634457162024125922857311704902643553427214112048585643986419968 (-376381358418525837/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267859706529466282245717051055000969626839298125923699930500906480812591325704960081631331039016688299744554461058220095492911359254032765999962082958570611110693479758294380587430009703316791990395905561244979961056448443769544840463950186184960 (-1881906786567077193/500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3256102147752171235403715469901668806517386410713292578709002858889094315014104426967100645764176105212648877608051288676576769638148372328855744569787231361687610474682306351454211195674919278477398323907614962258593292612156151371390290495439104 (-234391977244242327/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256102147752171235403715469901668806517386410713292578709002858889094315014104426967100645764176105212648877608051288676576769638148372328855218685403968875550891469192590041884402264713700930918128521552507658077613525804250784330932370511134976 (-1875135814640388927/500000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 569 43 4 :=
  .leaf (decodeClippedLeaf 16 3223417103818077200779282667781708193295184388609892985625281196233139926081634632251434701087977385113621547525153009695301251454071476395789958599422476519245590971354578883225684842588521881905675371331189595737927183291931945789582692050698496 (-1856313016691796501/500000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 569 43 4 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 569 43 4 :=
  .leaf (decodeClippedLeaf 16 3233652193409370832465561514892943163263250355803000648533097888047826201418991073736371912529434750842287376729473199590462381233731173319271870998657242117753259407262337670581718045794165227883812568170884077335185189251526968917749611624300800 (-186220721762008731/50000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 569 43 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 569 43 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3250849862180503701360362259797318753339172264907704207741952878948602463661389386770874752980323502609538522615127238764391891753344540461055473683825269692030678056656832238400197154561140151649113484448483799313430373061917522002319334916046976 (-117006941076985989/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250849862180503701360362259797318753339172264907704207741952878948602463661389386770874752980323502609538522615127238764391891753344540461055473683825269692752297875760958710088264772942857416434169511367363642042585882885375899816613203646955648 (-468027766975970151/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267612781619998710289659355481571381491516262520259930142713612210199576393807475184643779710689890971424092506443154151624732058320194096572135563761076811312662812951471544075261738063436200529111916246913968702455354224134619409429674272796800 (-188176455514894143/50000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 569 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3264967064565234192341537143000694371115720871841911709822652414232843504972793816375257648491159581784447837349616758817089444585255550647082821956332836814437586961931374187762301295246048793120926329296250061735755227094950309891990067507101824 (-11751505972026417/3125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260353423704034096914871261544234048892833233739742476508060664778539332445424285566181296747361131621083927515965972527352028010457738810203797369343437299981271551892432021446206099959088667655510840662086214340693967145888652218386172920889606 (-1877584042376560671/500000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 569 43 4 :=
  .split 0 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 569 43 4 :=
  .leaf (decodeClippedLeaf 16 3221969545606720143300429019708172211685355014382466604100621997313021977521250286792163111823409902846603859665666419296381309591779564236463959435401855815759283052758850944734358463608582156236327672850944708359635435522747110591646456687984903 (-57983731404128481627/15625000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 569 43 4 :=
  .split 2 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 569 43 4 :=
  .leaf (decodeClippedLeaf 16 3223249622049314013519264943171798421224276227018427248812818277188731358906509634791330900519074986104322108508208215572809513370563350221970787851859151375473054471569728047664530198858029703747616089047684109238289648274260864730541985403666695 (-464054144926593453/125000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 569 43 4 :=
  .split 1 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 569 43 4 :=
  .split 0 false packedTree4 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 569 43 4 :=
  .leaf (decodeClippedLeaf 16 3207360993908467086911635595296175754714314224019966299901508356183934943901395499719845831991375712089061872719024678553576236489067374364231720556852238322895413854753314957918303692029315991555836364534673901868770850525759812856142304936304770 (-230883318941367219/62500000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 569 43 4 :=
  .split 0 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 569 43 4 :=
  .leaf (decodeClippedLeaf 16 3267301703118546275817843307603398670102560726428591326249259976990228310400042411851692851393264723221254322346522599434332268004513317308544889823598382219029235774580082792176085719808029129387544404460478108078282125191897693731104758301622538 (-940792720669409613/250000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 569 43 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 569 43 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3232261495649213862356984273505117796975040653972556895133638066930909077481794116663962869524914199131157823397531457329240967478693838264609546401357087553447362071939235550274636379072370854484386543310989158280758556077541864796055046468923521 (-1861406348794774737/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262969056553057286909704911391734706821970741120471056853338827864512463272424502108444676751115258809815838663589921852331074598189214478726494412195625514474829624179771587984781155732132276863217137690507951321034040262011505403423152456761608 (-1879090319127026703/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3242410890836272627982247919660388971150937998169543083911229409257896068243204263477159716799500346107385366395484679604003092865575728655086259510961460480859673094357630116372479327073604824246893742022767929873993542241432622159143378091933957 (-1867251206889829011/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3218960578046952138195454257767484214054902021135805688756009810574004082641218001384758424467909312174687525925065176876112504006913059952368185757391766549685430316528485566837389401713610068750342669668219378145106149828543964397715486003482754 (-1853746569597192807/500000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 569 43 4 :=
  .split 0 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3250847413768954345085556623089398933409607753790469563343077760307553132041451247914102766326691234910051928520841154910635208352315313647745653790518430823221626979469490472100745329196160666846184484266571438425037812020685266947840772320743683 (-374421946235248413/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2912775331263827060945742811200197452704434812715155282000027805244800782312050187892618022172848269783155968706218543536016490720500916281887982696392669752556128052118480139567964904503643283179351003126222306687957922032387562122386843669266692 (-941427110578394655207/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2567593452322710226269653169889200388469974221778768068601353296952029602921090275708885326188100980560455774772226759850844792863438013862779952621465841844594935629599020640113597748693011385482299512546121102890389364914165109376232552108646530 (-940749260408347669281/250000000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 569 43 4 :=
  .split 2 false packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 569 43 4 :=
  .split 1 false packedTree16 packedTree19

private theorem packedTree20OK : packedTree20.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 569 43 4 :=
  .leaf (decodeClippedLeaf 16 3180618817837677303310592296335410685711769927528039767336820123212576488541367322266612633051211960476158923121761321880714242246631240195052444284425687958188158185773135149279398361150274466384324180872941784179908657954639802497751662955757834 (-915833113865898039/250000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 569 43 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3213165526519220183683141814512264676294223784133032530706123061095901571714998755894939277797780558643050956945900656620750146834956176175955952012824644639878258879851964496720660755492036136263360616082397543787641243204976864918648360548598021 (-925204645734645747/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3151063807600398050409071211336009673118219639114286541958874292143691521800575257473007397551924571809772474811128760774365757051290650922113545189382921567156578745603878511990162064380074209582789089328133706735914571964973785401217075574345857 (-453661489209641217/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3114933379771289845621785300411569262699673228308735612990713208510154108843605528961358136787115019466391559993610744896168284439491433234119670646727384447372453997454515175363248087761752200414994590516652975236027165530591951602289096060903553 (-941344563080814406251/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2551434977972782994999221865181235955277600297054233929193825968418215286868593917911908995406968509759445818038465580362230241734443579424470397679293527378776699125334766653895146977050898229019523224362171145035536797338650767548515294771310722 (-374464981248337501017/100000000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 569 43 4 :=
  .split 1 false packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 569 43 4 :=
  .split 2 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 569 43 4 :=
  .leaf (decodeClippedLeaf 16 3259468322928863641328500270920106819630267088145710319621120177197172831296590574504181732019290609299427400241779675119016914755215937154267177505519383665784847809175675408147276099449324783484161384201711136549564270513351323421977718426599690 (-1877074350175217757/500000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 569 43 4 :=
  .split 1 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 569 43 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3265239437326658529080812008430508809202714102454560936922950036340164348582415198370404790651830923153856613142758016919902489383303613264224224662984904835998123102027981745529819817968600200680664539429029713781166769165413468227876190903238923 (-23504972600549259/6250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3240560490784217401542576957143274472163840749719400436549780501015421175827394759399785952364627787152304248946458663409516607197347200112282490624164544937401428964615437437005747176199031098065071702730934668839294630895175312273695932132786447 (-46654640961935081499/12500000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 569 43 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3229484085309399604394860804284723670980791779245560723183671491243097455640254557493862005159456518476945063681936201753069259160662133106894604457029003853805139873813360334536860044510163538534106180710331109078049255157655179154117375832260881 (-464951717204125299/125000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3230353271409497846520155507834097845987716671868559393957600512627690781470355571129123719950208857787089426181538683651697604567937951414015294509117273576363608676379375351503221565007893281195799103899724059209531763105640774727547768723108115 (-930153730866365972919/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2599377949651326527346497396126089585833285707284069047417485264259468304337135395966135269996698289690647368504944817517267422076172900475720206414858951354232522728579512688886412626789198853593317101164157326871355691848023969284685923166331156 (-1880481784450511511759/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2406907197721337978381588623143915043704363067334742641606766223002916063139353689009194222256325683240029470888042498274369591247472429009756361448908659191183762442802394833313425671119355994321192087386212583795993425228085628304022802748227857 (-117184076100932382087/31250000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 569 43 4 :=
  .split 0 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 569 43 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3219999616186568951103469270284551390138748608064608980257100969272519900690866636967358241576083430489668307512767875925129066316887115053665481556177987431645700712830189469598148720744222171989017577112310180841471832273227874306831004472992015 (-37086898391360236803/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3138753689220841238880781456786818479734247638056138271609853834609574218220231176687756500292774423865846423569851187422290174175538519635638767145903622721221698817749125422536445953588679260065717456173153977424637412044562975409959430749597969 (-116989712725881381639/31250000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 569 43 4 :=
  .split 2 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 569 43 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3269270434379854105989431473233679703526985299973802695737497771374421829664836943611040379697634937811461531091283222910531174080749287519858716729150787594847484749666805819913893238853020293950466207906483651994833048633823526971250901693055253 (-47067979850731264089/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250316863823706870488036360599531923846517944373381325219133666046634938412744258649913272512028403342909026960072361596735904389623222723304377898596672106771405129490616118824057579305331311206515310573191045450007427534378590012348222047944982 (-187180412086359108849/50000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 569 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3188797293821192255146153357593502805074665102902193605730008795237230690055610790182088533497112867255527071519306153595834317905883953976363385423167882884837171209918036531146088048270900589294687441869771029840380203858230126005473633829027969 (-934646234476848897/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2832275153990394572374826500752238409916051619092654101426190995477476803985240975213425616587354664351099278517464716156971988962475218883428568046805279418184901904299804166753640609858111709692053579216268033295978764440916334488864134000443673 (-1873743002730388526661/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1900457826905139643959431591071086642919651818180154481146187520666104967717189319975068546447531630753301756552760695634333741684826478764684499715645403779751275452121749986549687897936050187293143697679246152615484129637583828017551893317968155 (-470732664161000961801/125000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 569 43 4 :=
  .split 0 false packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 569 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3154454362704860324167401769006620113586222450147041848263210795102315609483682501169595222552534793147109573914536797233776418998883345732697173830161422584810787997994981698016846978554249347723155948082042822433437293777596635150564508348625027 (-117656253743950353327/31250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2234463045732563006361105717174315226422530840200268429506909485402560587090605035384905603989732291313717304783658621460493665440679983867145741539853641472362664682117931562657770074297596541424586935640772674546693888037166009696434185628074115 (-932378713830788282997/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1453052030841552421461293696667687545786983724337974014329317316021358916225787704134413811736480558809157100709602669521844878331192017055363006520380209155393536722675467320342020947144053619259427190682349895829878906762414566733594302272422169 (-373328574853583902161/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2809542069503510840032310892494022614779715620673123066438180284014934957481874766136273911707023438175962782715178524002977929436117039313917267978945662718305173944019284264067611734969488699067977532704713283104161149011736809441276000915746947 (-468568688745968673/125000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 569 43 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2946975030304508969979763225723784766706592069316748083977767077858455218218094458316188778684947904351918655773127503693212448668353709413135187109583066377044519139941660649318369115433818104099608269965752221588174533925040270875639621636968736 (-373663935057312981423/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1828206426283012935517712878816650827829365965247824718466698784047168130101282867178493726089825874416287952703849479873047984905713462861620870970269319454093348755268879116468956805053770008835496938951924558636287254893360319080455066066702625 (-940111543628443786251/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2207962220527925266445588377795758473550737291579085417465706208001728224596473503078614493041453193955165788997682172977146180349382102288360770479804569701763106825379730378736380608464416957859291931723759891327541486134492667213175565639209243 (-1871579936882332342617/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1267395625004928372892511017248262031705326296255854017531755269872566977471103034387088018226542223174620106341434148420282096892022927126698486697609754494798778694304450272178327901402149584031716903548761256916665023507213554474076573561827618 (-1871977624638472293159/500000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 569 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2867804653065671101217258659064991770758088635820023388317714902627837355270558051843774014532239671143906348937562610914488276914833470593316426915916638945546183525956517304285658301044429501505228270430389212831862038836997445706751896943661187 (-938161335141984537/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2267597842030768899981427746211579187012371251809109049691871924213187273664153073769265016900627744850188213024142244865474409859905124231738994087733536198316072883001857139321386835545764245780343950295972188538514021856553856298990412901503107 (-467301011824505635341/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1543374297562342317444077824479752370739517204185279236930323056962621438400180410649867686864797893607682880097352018518368440094911696546558201314533263236026755515271786491778513456672780941405036103196474361611521391114062768932754777050145051 (-465253332952509326313/125000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 569 43 4 :=
  .split 1 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 569 43 4 :=
  .split 0 true packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 569 43 4 :=
  .split 2 false packedTree34 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 569 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3222230978656966096081953971047032520312055538719968593433940267620106061456757405603031779759016805819404481984386800279725349977521209209152825287165333385578874428793675867860049005965362684035545952349998243935863950409637828394578368996983068 (-231953743915290648099/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3037121923036327682299672347158301040384109947324540437333433244765654992655483691461035574606220568657829246839696382086900536622879955806537887216732807311090945501906575264702564370132301250449000776388311986308665714633293788000707918699225369 (-937017427032643682229/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2758657748099057779856375225184083007294744128079659492130029917640445143474745584707186419434618676334551445267011811966023981368362228153430828419326799731715888755919648321231872187996704984380600594798218589532573690260868323612546808075186307 (-46271574698597943/12500000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 569 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3239475870514687376265173269032996241750871910972556953495743137477831197874298505594452054238311239306081947228736239880924038722670371848686391227820315260428892715688366837063751101018062836775672654054892289611916256319662234181735423004324119 (-932780518200151695171/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3107445381891685178779280408849079161317096088327945616173357164140381719642240410877067672127545800998936106604962161363810639216625955565724967467076391606927820476196527574310024237660151119574157352759368437278500621071243193777998826319872288 (-232638055551919342209/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2827063032786912745114846892942352601075106110045320440148776395058589642676164025157550363618514618999077581780136177588569207465752846199752262316922890464777112902508374361281747683409295496670256796050773777990009925274243991490799737086304539 (-18699321970386060663/5000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 569 43 4 :=
  .split 0 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 569 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3192254242553738386082337859374356997378960746504211592827513573610822060066150529103889482715376571721756507521127795470576116410741665290388289857584839271275693462764839104622900547800759304547556214423505677090349267613517849102618947412291715 (-939038602697493000423/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3217494396279659984365725680221957175185209113319713241828763772377891446723598005299034804184786540050587127509106997180107272428877552913143025061489407631710509191931475263420935008794315605385514805416528234395847374188199608767892245544403075 (-37058044469982805071/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1752921131187788984999389647503908243283371027472914028290861073233072191997667168915626057024103264540671759227789666191455552860901962400328597026089247555889370486343969875025493261268657464452845648346692321606399467514468698821354750722027801 (-1862271464176744870809/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2702313833596095512685066587794980031297071738454967179134888369154665466691743786939934276419586679301047250385398211050144304231117797139692818374757200609412651748552892458850202029293616176566508688129076939967290671652111350504800074046869635 (-1857545763121386789/500000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 569 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3269273716293208076666057645240576303026906248653355242827762152767617794177870891177193727714465300214750418039226893498753819540038398433447030830226222553760927582609331287994535682984606721978697881457103134514872626496268540873184970073542935 (-941360533830979470993/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3077287333099132495249161882370840810743748724681147990881829152993305883636226030733554499642841912942402101748434835685111697809526872321315803628336314783206001430543246844612743134785843749116375153625841323645604174099385798858753300926243105 (-938261153827628221461/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1753028105934960518401514307892771359564089741784676999156097443599789263978846362233736487310416206506023833142610510559793258490828409420526587473701314779766566653623741777888583688393652613453629141192972065832802117583900405954081223502270754 (-14994289086018303753/4000000000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 569 43 4 :=
  .split 0 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 569 43 4 :=
  .split 2 false packedTree43 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 569 43 4 :=
  .split 2 true packedTree40 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 569 43 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255019350767838153417169575030287237983982978973599613592214161828782875120270754123487508319533394239807752326212635583615291227486019601465356567928799287982539089514834611859753477545161107921016979365574145428687567501508542418161920759759139 (-234314035605057599259/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3215220499170322078520196255983378979855639238418559836930501887781275775049495242361523980380690112486478593904189706262411572037590494412694848230533832765085782829658149979098041247709122615583590588531676686410755301212361649481532762154475812 (-930725445464900667843/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1516557861690192069680677261521113518848913745980799933963657047777797240931926929149003940117126933306130746658634777649175655390527819363429186147578018734494521965066232555428844093501780314450975130296251890840609315381863259611981359986635044 (-233822365896887531757/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1526438634873945308568087330790620421392660317938519696301980977732547371181321132410661481637458477499871540199125645560548062333288962208578489876204855956177317595210227638312487555588536733637172445066083133434950442419686759062775957101068582 (-375109813915825426119/100000000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 569 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3264597719078288016448635568962734002995847884175485269432272919830877533954198157299541655373831802432682232568007768877034133397952342292209501305115877654818941245272208122819789494255679854466197389301803425833934697685189420650101283193118995 (-94001412344080193199/25000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3146856941666535270561992319328429071805099327456576333238375029701425973010374537201917319235337211874961319150390296443589656063238209167974946074503588299733926124085893610528700761964259618189261529079187305771051848270917742659723238484582529 (-940392973978956971691/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1555375473288819966364275638327576867798649337165093040844970053734798951594818115748556207720667099931418982887747549378070268779929324457959830521586989869035065624351990194330405237772639075557142113310031016514162368652885486731178104124268836 (-469691481344467453449/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1461909159622133149032156941925149956151731143400692097584575257280393737283742691226543700411981404565389353894510782523567094281729911239212619672183132203262729188691549654945413509882369306554687172545661333862662078430470384166268390480744743 (-116834664141659160327/31250000000000000000:ℚ) true))))

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 569 43 4 :=
  .split 1 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 569 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2563858400503837029105393759709762102407383094550650018487223532883693622514258953086449488070006503384620796582206658279868238089289230066026310978759084653286648783794383685075757811059737285933958759214916758983471782631707276761535765513060643 (-376201894611564135969/100000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1958698036153245753568428041345953631115218677921432045223409921195786771586600046108434247410932237697272144072682116963426635748122739164686930932846470480706709585573130855990103436940141240754645690136467361094156517694703696931872175829696804 (-1876140626825490214983/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2304593054028573238598447390923402956702846061863457412626715867779350351424584017669294955944926253537592361644975169245196079733113339291149369222425395403368253540197605412295628354394180340529040023503012304298890699119707937898907042000855332 (-469821808623497943531/125000000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 569 43 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2135744003696375446285671054196459836514197366485833893588990500471063187868155523046646705230910252123166158019482487470685482529706248593235538769270135079730527855927665116994133957226269951438041764610354983838843765296769580308013553143341347 (-470010828169255902687/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1458630997026568911738224591380790166711892894078323752377044108763086452830782792771770890020296226058161942973237754755796732599293557795385396746885300502661647529507914038778213629400100490643015794589185642847031212396517810090220736064577827 (-117284043879579873099/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 957388694309164483458325678138380377574384083538819146400774551599324661722951106292033160377560046932720466214371040862337335678315933765230505181809811923031545354884267135103095596032570404599876999971685917922728702344047353672245870695780644 (-941198401427775545091/250000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 569 43 4 :=
  .split 1 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 569 43 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 886362619479873846426844418987149389540471411503892492189819400412173198183217996449068596731953741435743131939536532371808062201503070423289739629333982920311346606937424613314835251251584645633658314725372179433412539790379412223647588260089986 (-234671192868220300293/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1245407144145359657300207144936700141830215446257025347244422190007577118144651152757091281546195805558020024523690938403566678218533909642025257812031006020386606999708626658339229399895766646593588533771747636766903031574211227831974490974949670 (-469175824465645780971/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 694048227278950444361940356689014470406860051383408392148144573004303004074887713601790552804361238159935067051207703501493152613380088233080895085866973488329461334487363398876322781868992066635007687313476343847471553084518695363408673386463526 (-1865600400519959242641/500000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 569 43 4 :=
  .split 0 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 569 43 4 :=
  .split 2 false packedTree51 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 569 43 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3090877085123449434811500538866673011877877984967590088769368692516224420543448030432334804188942853948924135733476768953179062711088864870971604675330171170854609101264792101706340981160304380787529084453420712629401084703344822809916906298298664 (-116133549072091765953/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242376300511402417272392852335293410499361822885591044812811952219733509983377481958173444700743060251244563284468574000595671165565793682279928903795672041146459037537790575470034745834171560836526255166522075628120085723662253845179667225215106 (-233403917014360094109/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2661770378371264111249079924706400316475842345401069052009125307688361936782852620011523706494178030330468675410531518662924718578588963512585979536455638377644047884162757322298968739256918951870164482787849855062930958088590696499004102096420993 (-370305235806883736211/100000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 569 43 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3225983039122030048773393982233529748157601740982275863392173449202470819709854090661200537939709186961523934742384904412758725542423167176729057823165616283079754056425576370222970142242623952516249758378210403153278483523250337927079352668246312 (-464447668296099667089/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2907487491630827697566624430353710737231015159963221014794479574143781633564535375117237678875059991218539206078493331532151398399100242337843409472320444920907214076684337905600483675818798845240027956609655012904547590824186487232925557080314152 (-938862904970264917401/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2676960245484021126969650886930292703703943844246585596553680131888582804555368281650570812210894754757291722998701473058384764830204634055681495150166222568488452197445505890347329000106392032400324539867668294027438898183748612457416229035520130 (-937344486919900273449/250000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 569 43 4 :=
  .split 1 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 569 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2148767781948770396489946873139156975010375098111985990231805413060949740435342676462122306692517010397852926299975081247228849863983112229103916274503487116384652973249901941139635448449917238429104099387042678318549433167371406195489377112838440 (-1881520623464659631967/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1730376756718741628557065747724718124932434396501472075630810267046298140419554082975761925325313699511550764956848726459364617535938516481780359766457613634818730301604028457468038531574714018994715252663743457902857306524233582106542485045620866 (-470108051491327516437/125000000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 569 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2818022247093182373028363468372130342683060518076800347078275425621620208467027364159793412669409718764865149061206874865917305111861473062041113892316506665638433962975707087050283594100511319684814100155692724715535534380409349479892696857891112 (-187935371730769013403/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2391079519399917265259053862622459541831708564221135986228599978996389131640445229309693877235955811084846598705011490599174139625935190679447148141949701380642307491292567185561221686712020162084826516073470681094105138501925177106438277092180259 (-468455413113316545729/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1424479094104965948986453766928629799571946433255803516269582815565720978094430744411240334058337760527887483576029202005694304257417958904570053202748475483789380430940734096452276762408522689295101503830080911723015028739907645087452067253334308 (-466881666417201414573/125000000000000000000:ℚ) true)))

private theorem packedTree62OK : packedTree62.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 569 43 4 :=
  .split 1 true packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 569 43 4 :=
  .leaf (decodeClippedLeaf 16 1158242494821714507273815682355637817187278501055527996288397627832428669563289380494814646208767142010143930078384491068185166598133767784999424063298592032243412760535837683271825507742376560466255916465882066340951099282641283504455978690683010 (-940869395180658220959/250000000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 569 43 4 :=
  .split 0 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 569 43 4 :=
  .split 2 false packedTree60 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 569 43 4 :=
  .split 2 true packedTree57 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 569 43 4 :=
  .split 0 true packedTree48 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 569 43 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2945336782508530559136463666676875485994711963057273092868955091245991962251294130366992468971713941972845703832635604094754308296194803068941084207102803228743371344408108002266227746668588933479679433866301106403846932658524789389448337160044815 (-188114368403496843/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2431902041447537239319061468067980480396362029102638849816344675613106126910642446749466910826015421886319715556682886291969935892654374345002004456508040978545055620381668553573535050295620249107089808719741321412291678449307267138727295137513743 (-46484100054191751/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2512382657475504774430279765282630214658336453608036189134951719561455857528471922327068425663903697143148227540389380530476211844059605843958745586807252994124310908486863232670040562802033915076615907201974002082743665989007079255901142856323203 (-1855885069186098693/500000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 569 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2906573713184209650941302166800684557452188629279495728327336952394049927883293705480229290373667044057813420469174701628783710434627089812027484334760926908810010212138746240011507975825122108939893514907402613046006861912932249266163520922091795 (-1867648704585883527/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2697576183294602928610105359239956992819205867802276819260587206597037372931855021028490533948692721510397746490772142245255407292600776167705422301090252556181238755208501801117155468934327074780771398505214150588434273181659759450324758754656532 (-373326685702464291/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1072833434719907950683677016413688726162757681871938702624538156906285501297857387293675460764996145371733770715814528595061350623679620232474584087993256917367292904437487265305099143222042377244929428368583457686271960353125875260986196758962473 (-935300755321644570561/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2165502179998406031319388006819295608294433316284929298014447855398215232777742165243900711396007129028676905881970304609234400897399977915427473609630302117261674806097586721316934772785626606512286629487097826916895062060860881852309669461000465 (-1863555838390769949/500000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 569 43 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2211300265018729088591736487264796744908067963483147815719618240643447837374122348948613830006763459073201453788759836073457929107092305537660435516358049758361949228917674180686174190263693975944536534771514080465609356963619981700406779817668904 (-936680788602534774381/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1346002659211912803019382439255228096479804927279414107292710002875033589959976882624890477466776943963584920987944372840405102121437907320461593372718027416213092726031228422224470810622783016736192630973571429160814430698182624552468552817418534 (-939501478037250884301/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1808163651197413850451621378807744352645163710393761389845227071971301733620171014403690114191250064602527406287828230530208372144213207096651367871809278740765355904164192728295371499956399405447347809630159671945358369530109569133894314716201233 (-1827668864788238763/500000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 569 43 4 :=
  .split 2 false packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 569 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2428233200928227861662104728292622742542736059229647079035891353744990754452657793520624083978425918787236250385759699052154957334280108429433839534079370196599252174813107026334144212457217303114676369575839645959242678899762519615344676958011667 (-927949004590677609/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2430742562297226262918135222383193313827913946404329150350290701971907525840245169474709082320718285109452174090397846218745000062886995116423169156121388219995525458478890432651929743554020331879279826763298666563273922778615647258932866620154132 (-470473371635187500067/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1832064523805718534726956316120630858187784795014584232271817038286457651838539981520769253268113847988430387554787334516319490982845612893110568542180169977526098223324402279785823537532435626293768483158717278288210579396875204668854174522179857 (-457332244461703797/125000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 569 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2600280866527560108142458682228658837943456583366675217171429028841881025561893339082787148327208129438293389507638102303449565838341010979024032202611891456052370214006850604798283731563734662588338736235752184981827278248930021147714939242938643 (-117033914848348950621/31250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2256040532061911601144525439657398347694780177496486956324988603305284853083230275662783094713229853631699506571172239121369068675805826756155176153938311855611365943127469530321316027275440247941942292574150729204886551807239587128776900205592705 (-937545007463181310263/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 603861586929848062294637968591168662068173501847057073631042767872172229572858153820849479187191828941122562430742637273759748192097727809599231113597408564018569629893311689201212267296061818751255776060908408697292807883739239221159854435606825 (-465230222574243519/125000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1384916019330287623421942145609762764414942894817038315161900019395886912582284220759255208403966650026858614678641753909449168367132015492996422647404238068084403104048887521072867543228704066817906646927012869407021540510925561191225374166384913 (-115360397898328489929/31250000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 569 43 4 :=
  .split 2 false packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 569 43 4 :=
  .split 2 true packedTree72 packedTree75

private theorem packedTree76OK : packedTree76.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 569 43 4 :=
  .split 0 true packedTree69 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 569 43 4 :=
  .split 1 true packedTree68 packedTree77

private theorem packedTree78OK : packedTree78.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 569 43 4 :=
  .split 1 false packedTree31 packedTree78

private theorem packedTree79OK : packedTree79.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 569 43 4 :=
  .split 0 false packedTree26 packedTree79

private theorem packedTree80OK : packedTree80.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree79OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree80 from rfl]
  exact packedTree80OK

private theorem numeric310Signed323TailsG2S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323TailsG2S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 2 2≤signedPair X model.core.signs 2 0) : False := by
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
  apply numeric310Signed323TailsG2S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 2 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 2 2≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 2 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG2S0Grouped4Support16

#print axioms solution
