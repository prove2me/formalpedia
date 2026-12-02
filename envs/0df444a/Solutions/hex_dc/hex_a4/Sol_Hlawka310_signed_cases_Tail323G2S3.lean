-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G2S3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:20:41.921801+00:00
-- url     : https://prove2.me/submissions/a79fa0e4-c42d-4d5a-824f-ff2ee4afa8c4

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

private def supportWords : Array ℕ := #[952756265913410837307250481637319871655422236469154268304884913225336369972835537072640175500231610703746707952349452974223763636477162320129419574007401797216287149892742040829818295146458700809127581234281884366032464516612434981274853707321086573051519076471363756942792215709307865605269450690940297147107957666691190947764709079469053019761282479366210076375745960607635685658679252078438749733961296107563584,
  980925256666390598456983225682427247745072099920804000481609298762514397594028174933753293849202968965996982210992577525886780849540866984587008530230232579994288737385359847596001045127675001584761624060769290824760506156127465303622829156633063552700667441193446127097687678812182594913441099774241572114973947786303488793073184141155231621466647342313342782945995802695371758535167906511524429334307119283320122,
  992285687137313971273771365074535622335737416397378502132239168117160118824398852436510624708163041232730217412657122023331474073816609071855450717192177779499992517955852537964265643961522649059576259195257720710142277738608418265810796722191573915092100110704892862590940587685485702482527209594570174977869009618603209816239217746876842703937697953374940099870620513805753354112086953441134670818323516322030719,
  803132122693753177730590003776291312789482025049775467933487770388841624373898322439406738891308162980544742910251869463896647543486775977622419342201169406074304160771758983793883367302669403359854607785300196468143284350998480675915231028787967849918980995914043584780173887448765374175645342503822001841953430282107122322155935290982528653502199699622698857152656471722992562616938240690001447146634636180946588,
  560853082507937994509632495964680007770920297749598692740052724130688391432745033094955989267403398797497023531086837219569100609764973689964885454782874056817324662318794950059278099602354004469361709561701869040588533853706695430648229221311264987159100309483213867338349921398030115272471010503769503288827225956343682131992287656937573667409822550626150224944720339576370008274773128800193087485385544365359116,
  1001832143998257403961485197754291692305576145576892668242936839714427504096847360001149531678313002627950962665119374305889928446956341014185394379067326350612516682877955994704816534488307990610891848935174257577993422787670118461061147586992187233524099312816101449508180725664296091211801881119821722602925721797120266892573837603367740377354152044136841080788186022499450030619980078318095383969562342077511693,
  995273348182996495047079176850889718596151094960282325849532379310666575817218177865696629912652499782410587187153246033343691767090375895199052574446345676824666981121597069445381921049719327695166646569029845728328084783267777179145641134615027355531199609756386423071055284601020007469301696691203638369450268538472122617729778556043242253872527989644816280063056065246486542169089151725832687631337962245010949,
  1057380630220292113557973844394732589906244719248688852199304847133103174278013029278213435620142577380308032433956153940463426261584622479726429530123980439049235439587440572292014100676156927133310282285424054350351189557940154827809299504030330377450785184671413221959108663729350102636720310378688783213402463132399284793391918669566384720035515813634731640722151305233347791714520790481010991691889293215992196,
  1173119535636347140762803511492621131863993834031810685618389677933558715715721326530575167381632085882397488807815519945133994147200152642503964846039720594816212333727890745998522208012347861039040733047317540087123335158243487146176997856113542231416187564115202998943683639164234557637203269188916828569405782286410974945640660911401313045552535267616861077184141592585593174683103598984028487825972709557304035,
  1053312369669559308817708492250521859398111267140423384277735254036895831057832743471658959701211746712251576124172840303068108679387287542490586665392241436437951248236656019240323935409420894033881972954284877161572618119861663913449548980503154586222127498238137815271887540975690753323829661638246733667013955814958206511905961242585347117329472233366917607584121391177780145618599586184530200876584968545587854,
  840916362178762405674346267517053254637169303011732360322404765188102451689494721969965643110804339880285549722919539034368818508299908292232354280577193444687881246821645316972842987770631901203448386272023545910694519183865339705921806170035054377030695990833576608894547508058547119733014276457577385516646188322680101495247900354083348355003943490286932644218946053304438966448711564732831898867124391016896763,
  856290332041246105477451768302598390699367277603877753635981551068552479845144048517480661453013516174831323477321067182157673066846875742412547230907682222143337568174622388574701546124807056927042481711087792433774295820752865981691626624094922721566428705080330064028385299398287037868647606280372901930058988168905468627050280964808352732728569463330631034643882310162217285878126368162844565954053827783413776,
  1184085806998968546829997910813840709980895346382670377052467805900127127135009045769907252345281831362401601928810256106893816476408062990672795095490189581425526240885682812103919704536941979672025891379180916138869432539242017390592442252545476459869457234311476293727613160192442250337912696088194542222150884410379319888237893632663429545704001358153434662960522585982456858088195341356606972409111373511055839,
  1113272160764700944283149284548637324520089956116223309509885271816943372983156852189594554116708549036219526817698932556205732979568876048513013710410319059214349732828228746626207349166393230878133050750730091301641037750095529158920292290466956624452758515043651951239609616778745702108355967214817424832166838450291484485615810125464682110816533813554619436907119538997028139682416796546879389909103011520529492,
  615664650869624790039541106351112846579006070529141138877298675175078697695833007029390155304666702263871993314279708283674106502205888787528516129676412094573822885837146398349447930646230823125204965233404140106871913664599160773043895471016333759525177676353358733369419835266982245305716803244579406807990661708402192064875234738215870320403391549973528311205009511178226334120729644176442465512159805471654303,
  1178777175600737633458398678663291567017910753954489466016276441092646733048155278957357208147153123954982375152320672005983043113698893517630333262995686476333985592648642058727325769460733640683012560897098808725811616189954190298296192051163389943462287812654752541597379927460523977910652515795104407807455309587373101069261618299622977589541219599424787144316132969598437813708132967577681894520137422661184543,
  690096877342460669070840914426200720585588663994058744905992150558569258932405337164732376966107492155822690330783826572703531808022354879171207432851747553959627583936247766912207333048741959143508576838955392941537390888434479020830479907312506459411454360233173648792687858581630299657041055576470335176908324700364635178208678418730429380941755839044392201272455057776615254501672852687470158471755303285568214,
  749174481560025735014785703584438300814168786860032005398594043006755962101928870310580210863018308160297232661932309553118411347194990969872504789057429222102948930196328790302779281162775431666346722216562175572724391571412567778496204923541113512309997126490771900089795791794971995537228624764110900989935566629733732048887639400491100739917553128644496394229541031186187703500207022266731195634228835356109681,
  1228289726981129502156340301333503212448147046959529837976491452482977263042029502214683696179683687185036582566649379847669563326644575114362166555598283874756522164732527371993591609927705007498175706936791389348608999600545135415203850785693067356304214998251443778076391505270223362901905542847932710871528691504791529898573813723043919245525518961265382629199814168296823836337266997280086875018389888666072763,
  641545848569318807159053760871916887950163749350681014988641586791861683993218523405614995947931732570768460251996454874102296460678664003690925266079147237625883447063733761992102489913592603429780499847286810936812652389847342791388584562025264139879645738735239567057332237189341055750741452062609848784472661928758010275090888430468190270536866932639993519594843603274703634183296918602564251268062872009395931,
  615781124314427371944686439945463807488066951630674322486321232429786811108156957557928924613428541387213005171376585946798408867016319543824581413707209507027182622289708338461182119255239404375405886389678994411493852418655961151505940798583241221515344338038966736690353660761131439863952194212202392866068194515002710403741713092643092980609173562112960388223962735421952664355472392986081322291170966661825091,
  769828397560942938424796666392506326448494732664685760140472330854939486824201623703398128987853106105923931202164981129013809389206902273207772530534787280288470608621934111947192339809637388096969012779591520942883218002780476015145804517876830525324237803257020466817583327414735393686075210270513920801309895479224570193636899456977061795137185388117877381495951220343075625281082220980110807516374252742705035,
  1103491721901794852916942650684394139268125494130168355985126908494098999971196014125104983737849463949049139850852693935328078315036621862521049678174807007659631760011240077701752707591329087830716642046497912021310627201316662985713467399993196447566031710818205043536996670144518051229244270863322537284927570808376682824841433030186676766108080714046593307470547260440195392027351842584936729629078251081034820,
  782201049200853960562214198070545404899057267520721012942404998441702566901609348269758428624912857409396502382091889483888450622743705898343460787344497179735148185583230699459479892526577880302515467033452216787679489474795649024723404094721877838398639572994550183543535009496459903493552167865909873809535107813023486239900270995080442896281136243811983544924127044439681073077179256561334837548228422763416113,
  762402590367366489633337548819785377257709312161761142127533780968638513514304119817351608212682042632833548617803023840081133824592216045318782477422683526302480943357853993724594089592403047113473680286754441372752840150135948871727583666807829515971093244166672698847847966960043860399767853279550581536596365655452835249438885019789535484893929524048317275091669622013143676336693252821363229477308547324417415,
  1197482819497978860407391381651061795936594963690695376196057514137747595872067324167584036642739685593905560002958281912673541624284409967182325925436300799629847691016732185404558140288975799054095132234774840150342228753109672508638841168046095654409687411977510736004476974714375142626946904006814160126426572696210099473723524749167777779294610832930807578802348753060715570231329087660824435737828476019232787,
  1212275761974169349896853452537840620497607797758014884477178107557255252461068469670201696570694757107755481404968932091007852613368670078771400977574368614243493076093386306895124560604129282839332325838889963307851055173498347619521825139591325970865461898355051970904708899320399235651369616885614327878511827033575596912435995508701170058969612067176383534649210514957576042813291642021484640994742136875932219,
  1045429329316167232961627794050766882049649188076608594045498525608529059796842938207480096211766942225286968550954009409833412315657708861296663860206985346527272405720563526656237949267673513506982406769360301999109717669483649876638055050428925435927684610804557995944551376466237884033820800282057311850654777926004860977613090808897436794116849673744634892290001758541827140404365959914156979274595309672985039,
  1205506353596932566681757886709476341542033655128438210273118526532689035046747614953106595135433668064630264787511304687314529731112107086299403286745262577131064545379363057455142687135939824204502944076390486041088430400700436122832297971872541050994980697091212674263644606045486323744691175603397208358513838202238658804852855588298582139678094916289506427406945599245503862408301818547514525970588611051250809,
  1047460001530158288124087189529373668196836070714687931509734065913182780298026271113603064765448286993533652987897734968917860875037554047629562586590002980704719188131625511528787116214383105790051519095821014207056219425846176878639470488651735909703112313889730533208470466185848155967973881022983454100057176933120047273113759341739181432823693942549025637378782078445208887526827657205825754788798957765479880,
  1776910688803340217742337597250077019113117470357815826932131765555685769042359981284429278905057400163808846776797413228892534460562454390368826332757354119627586761431986593684027479065238901014988428325814478956786000312481987921674586815042076095462985127182569446670383667108694250469077947002615421787987825372713168238225674836295]

private def model : ClippedChartReplay 128 493 38 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(535576143447/2500000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1331286496549/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434977075083/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1219888528027/5000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(287617124439/400000000000:ℚ),(131233723627/250000000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651284166539/2000000000000:ℚ),(6536494099/15625000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001079528149/5000000000000:ℚ),(6536494099/15625000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206749835497/250000000000:ℚ),(1001199995243/2500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900357686857/10000000000000:ℚ),(740164576321/2500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4345930306757/5000000000000:ℚ),(740164576321/2500000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1478167079879/2000000000000:ℚ),(252447082833/500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(112903933503/156250000000:ℚ),(252447082833/500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(878282878959/1000000000000:ℚ),(77934087541/250000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4267577708579/5000000000000:ℚ),(77934087541/250000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975342633667/10000000000000:ℚ),(131233723627/250000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1899800427299/2500000000000:ℚ),(1001199995243/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576848426359/2500000000000:ℚ),(252447082833/500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1762598172413/2500000000000:ℚ),(1138402250129/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(1138402250129/2500000000000:ℚ),(239316587437/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224427764023/2000000000000:ℚ),(252447082833/500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 493 38 4 :=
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
  (.leaf (decodeClippedLeaf 16 3399088340369983455357492340334242497245592747900866213589473795646010721148486853945851932959953346862868903910184656095504459486313916311048952194090689733850961506548967320419715806790603962833542470907635642847310914438457454747314084872016128 (-385329787044225407083179/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399088340369983455357492340334242497245592747900866213589473795646010721148486853945851932959953346862868903910184656095504459486313916311048952194090689733740911165295802104119909249763892624909714563094047467787540320819390090269868441194811648 (-385329787034307831327819/98425000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3388016753577471527367725042225286967326829247102032221080628588491893373965968649173820043720607957556676203447393418143825784477584276174783992098760224630232133021689990535665491188557537049402014870198868468030509743717607550621051218435854592 (-24004667044445804643171/6151562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388016753577471527367725042225286967326829247102032221080628588491893373965968649173820043720607957556676203447393418143825784477584276174783463780923827652712950667977948337465363205325218723332224612557054105662435453133693558624091052727423232 (-307259738194366001743791/78740000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3353077321685641694263581000714027916878844518836315121639850923002973824137055867286921542855652388360964447582555666569692361440712553057240591081496259944681764126010215417358101390248789702904678943817556830350572910358821297131073515339469056 (-1520455375877250773603133/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3366014363656546918306238303203957055093135307786365652898853803164423569549362613318210648192291242186831639962246268955653076340155115001477976464012191808580129821173318446089409104526809973485351487592144709749850816736150226622296329105789184 (-1526321709702598603092171/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3381903226219775256765396340085775966830126004525949858416067913007731313770387144417365478945172578016752466281407289803050550254050721519271543583395825804179224104799072524676823892704883763521051005269301898016515374530882790494326638512009344 (-1533526526876050968309927/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3381903226219775256765396340085775966830126004525949858416067913007731313770387144417365478945172578016752466281407289803050550254050721519271543583395825804919312019555398292003473145351860577086482080869902421232064753233837507092041126238843008 (-766763269900797524984637/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3398276848222888228781732808036646125866730507109640314730622903613463482196385579947238985253485078399964251859130632909696166022368776492294427797723590724360139995528319642690250758574136492003227183244994797122573506876210646815445021811970176 (-770475569606413773657477/196850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3395016892432357658813489926370529651358019762350841602277891082100929851607268706037760121331759982363282774260304915686732564982512969015273104611322201520744234069276071318165660364467271223435454688540436803145942022191113501045772390274945152 (-76973646588325289769531/19685000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391039369729281687414408865668111568106213756885924482554353694795128447517494485942347306458982638687868324205853973880894180930884565608662381722421421922802523848438235155686057386064336572760784666700693250666974802061133112345649938014478464 (-153766933358033569910649/39370000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3344404683320014557584750399369216162845221549683364728243393412265043100219707616489172763008252831923972384032048094813498062553790212784908970861747836665710736624565358215903764200350423524618055515066335076095961483767908063299430236897759495 (-1516522776828137685130983/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350582338222764196263277550727385846669185685182707862894200569134826313120924001398024954563481221509155178542351948115875934656180634064715760195652816347490152057966460171792415296301468396079786474992370303055496105854445831814613499210453255 (-303864805014262478860323/78740000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3328021580233879677340731409697100551484132889126209824717844137484112026189243063412649177521895405066196828965738357971312494687349369801738658965226185966073890054752278443516721281575393651281654223825009166331401539570782538156282597582811266 (-1509093841220517344102661/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3394262885862814341814877070209910196893902471804241031994848411554157764336857298629664533523216131295887071569045569604089903838589471817713821269589473821520666290073998218140351891960496009855526684346236831371669958322516949942773177542856969 (-1539131004245196177781731/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400783110007052904423138689191911438581667220998750900612975046965975257152867211446522731596402477781379666931003574660790803079342652295304922463528283999410514407502830915083428818490980219587753737245980655293983942805550852296572584946389257 (-1542087613699782874217733/393700000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3337900139428465844790652205253230138979299091891534365211462997020088797085852398987139535038599975906433094526574644066040464367667316016058329212785341165507356326300961044595878836420200348697792535758026508200953272257019952163257004945592449 (-302714653270556611463037/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3396711453693975699008909225402343180992296747597401427549606968284874497057895666907776755140604214959973197051311030413287044034175045341937507154616408607108674214731221597347684569136918151811431443116486152748169284287674761216865577936179467 (-7701206708202338580400953/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2839493487989437879479407157437917691718006508220577561460321209546600996690409838160759113972823760608566849466860980243644285733418965862507629203627094835301742040113344127787050849344039878364067860393268041407993827297832024802473805085724802 (-1919924447720405521995393/492125000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3292957670056992982724447224333027866293408225274005979322974086666594283589507307372692686444059461795627117453236359849470833819148898449625912216405122878632398501200093118234592782153791610339193759008456061111492562571336445057007871255466249 (-1493194114698584490017403/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389025707511345973044419082343835253382480078069561240642529470686331949560763467271571751840215503620159325100941679782848411262051010646478410967311924931069054497371410387622703383568703916624221803780765626853439512343245614409577233495818505 (-1538937723057290690986719/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3391426531317290643203508015740327697588829900793859258638182449420459909916353076366097597869007939103066217822068127964299545468449310181497518834947824707673580550810113605336838535575895991066783757762032398657278203410471943811352515561738505 (-768922438056673485912897/196850000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3386406323904205433276516216427295108868077831848704217033912781805855184896386358926875283304594725656681728007022985119682331140254710583712608602357176813026941817058152810817424618366431382792178405969817821748924867022190169988668489002995978 (-1535568468487830818109177/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353762199699306050200778146728216634480121806801893378227608215519333272244306416453995476698589576332315176625178415063731604562831057415661682518684167914422476975433047832429055407420457452812846689790443733910727077876063748735210726227529996 (-760382974332751097854113/196850000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3348568467629377538439004970952899944567366044128771585243351256525121248506953280679671588824766520387730469570500282604443165371050842470470048191357348447027867041465468917497035211752159258784436513701199289688314488375130888583251141405004047 (-1518410846232247500791859/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400687856379002423481080700831408824303186290041465500440672219812662581802101544888476156611940569779355591654673493825703459945472737716485670440767668762033879167075611607481943017302156363640261053050760159051635303279293863426874704323145999 (-7710222229175372499517629/1968500000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3331323627865518532001186976689292569079032393938183484002389823637419669264844635407616961929966024953411453959443020419433352972918514894428226742153723890496057603728422754959709369532455067121055535592555097926737620426741826552326435149766924 (-1510591181651095277683329/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3365584823711184500182809543992431959557205464044998926344789063879512684920865822664031686909141872630574901037422743871594886154916185762889230930917092950484747572092986195414509699685680870520186806555526774739204468013436823444944367386206479 (-763063461729020409257847/196850000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3375985076894349417816954941146585589322108017572541466505859401163882721391931192983710535786728926348771237249689031768795259217968443891353084413231662183755717753779510864363726949871643472893788177970295319162860259339413473716833510266327312 (-1530842929152776977073421/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3133967982330955465125086397892291774598170121531105682128465812235551246072537111532399963991186206916365268752379216541473617215456016281742247100218280959112303490060216658888743958260750681214870805019688745321885115451290375974421518936002834 (-308394779989058308246209/78740000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3234153987542376995467696303934465377796988783239155900286895337543163833825234568984828053146014195714422811617445317994268645015704055556118400823770743351670559462180792393883930842757992346245891808300267390626498800558730118332893266459259011 (-2425810115092186072617/620000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378438984346443177031611465819122322159669500859301604765950941117561169860535638520212726090640612115763235226957949082519644812177109146007345260082380649981477865805720005061343937551737205209367574190628364465388413941453812317378895538245908 (-7659778515561275918533779/1968500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268641140517750798273263261442788448267182228582618307573938839696414617624802341647953498811289649443206497058428789516401253411801593134965535695691119261024810442701721505040100010787834839570105868436490274874789654341001310475355984720560407 (-190627137319429652891259/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1996231091237083434556444866752450139998874396131961367594633794140365750422721970293030071775056220268409556409837044008537330168313562794050880935512859880668421214049049933722399559191239460502009050330999212765066294376901494296044996087337241 (-7659739405731758667053829/1968500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3110226829505863249086413321464590464226747612859636243335036364475986064573049050710396172187407095607513607549409638931489089723286268406016635273668140823280436696438979888614826219881327422263146521149349154408616966490752933671605488432562307 (-1535703618445513569502323/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2177363431609518779742763280192812745882249325280766422710039889225529806410785632799311343508933006845441227606396571156149330687326008266343089468024844954398701352782523285609923187934177925532761583383571106993718962119894058903510544657977473 (-248490393626743754785911/63500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2870421952918302201810142131820788934730700027683548153676727205448380667935830148421979035973942931973519018499791002276775909661053135435765881749443123834269114375428333045783150997743410129274107376828972750492384560306933827526438220153843843 (-1527742063169635576305501/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3258982156954685351456524478226080333685726872361633717142449510507942461853397257581054663318810652255522807563072987896172994818310416651369357741938722575924404411198078945119188051593161426718023446581933137371204707330225754851386636844323095 (-7621345667390744247826773/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1972250853628868750940218442336291826993243904602659103757703345824734609182624665795006064656292097198440866044398523629030158411699155330053951832933423274064416680056165743045057297448026406230271519315503494404066804608989471896847738796081436 (-383124044046166133173791/98425000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2451572423555219445941200602301346953951452114364081995524948917794714097011494715802748320847407008778624276900376640243131752844244574729530142814812220235254498667913542681421022815810382849578986585403923682841087905623022816597162844297806110 (-3818084510937129945457239/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1484772244343526559511221991110223786241137567721621663654415469208635368720269627794232584251362377654085902606268207130045401853198655030248104307396607404503768215726060734535967018866580652467194835239861795267164643284882325396014782804033822 (-7615568888919560389586751/1968500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2822212755554139658455631546459364661452077733745327495206201376078823198128717682995924000751507831263820006471516340025327413021640175448907208472398519433277678136218458539186098065050152716372441108077275563856396376213533369532479677040734339 (-1528313511639099375473721/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2381877425060160384190745771111798519069134726758796241909728212103015405328027665921138405808519201715674892935402407428332933779582631942371072381137963234237927756056265888769930230454836257264174659007498087999582318671588919320031001255170325 (-3829002905648792175946647/984250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3341422153395595118916278115469926273575503687594839334038714777202147326599069716072172856448679324626249814000171009188091402843717530027072968748087648471753431166325456192015751274652137269065154691799386594876439151020014906989879613663781147 (-303034072497574806227499/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3081848307065085174515893351548935339609441744644800107368915996936141546852101172499285550607886690579878832916757448339421355343339960076666882155831663114025180299342921909742449423599403772001105735738260292628726817769670650996277513938682130 (-1527001939309557895746261/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2757650461168790529483118935962090198499997741781002451173404637112254066642558246175915962373422101524840916103284671219433291140519411530189229087816484808955329879951219153606997950648781899481318809663477486192193156155292167116385738381172867 (-75231519480301772339013/19685000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3359030634368429028443740209984068629232579432025840388315082714510388543818973020709586307935248250766460447286494515990918905729950967296192722967825490950775141634331576967996869697866518059218227228962982766423890087112560877173431123133456661 (-3807887277371085241940451/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2972045931070332815346625017458316249401455262077247003069154507341246633257930564769231047145457670064557461540588514161257129249247898625536649319793931137267791231608654190780058475766081109004172642540554499461405943023253196898140973512659220 (-1924078259351168024994987/492125000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3365972844847929334837263199868017907139378119151544340292926360263025555720786890049908135505788084419390564272394387448898263458413278237523778192627457577264394352039141203158509794051906773477289226555642292191692514063712109912838654989803795 (-1526594087354974955985627/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2509622594391988506031794843380293575833116348174227620765508839050503982160955413889708109211392388082747475272709294040055926055003935726122204046341128442519975344393985987130148003941236754242918902723441315736961549139976963433383844045644051 (-7679915410317381177591297/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2721570981137458500920497765839761050820107052028979225133652384065424637989071766513174566460835051079743772316428789829668403815064302472886694144698560497374090383298843226608539878656970183594288866543391235297911160811880556959053920758403203 (-1509455425763155470374709/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2759746770299989635420579641685812883102343518265857570825927857147070410367339812150003822939046819961451524162180906282648629021069865515321224731310680982987695154966610322451281330128493696720461471793450634348950532046574353156460793156178204 (-3846092319617485281358659/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2291288385668192843787891866059852339522607679379275725457355307777789090590663195714544816493712195207058493972919723760896955895927457659625440385955970504292529714768601542540628997978055776728804254617289489231489580865821162457893106380235038 (-7699924077960497155953303/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3116676909263899577236271221214557639858932243935402409554388310929668159793048400736036296165563366042228249798034591957941306818887256437439158546769585359909824249143714939468767690115636961365496276805718957433468489153558318326580481686380675 (-190577361617237809018911/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2281885964379204684445167513760364017925413190676854346681021429214303809737324569154893002599029716464849543594130458027828586537867671458942277196619757704682835962102871913053071407435196275938404266799625688479243464898728710825325269339259157 (-7669020202235407458733581/1968500000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3309732701319579120089468742877044939936351790799381432109528903560001703432634057832763959264073480600589950055073510458094229251747476273173158670782263466166699187676649448056030119172541581711680172402538197695264144803556199315084146584940831 (-1533863550733000895099787/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268886554705198420899465392920858866470293619591186140919927255994422750784375051812633470501794211214116044614845287906751760590920685485908420618911974846211049166019932223958336568669450073957640325425891748636274388242396079921113830439227680 (-1910344070112413927411481/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1786202467521929567948084772569036916333897123923219149606996188578933352448835022277513665171511411573550830267750973390970957802764055617774089849322329697495358799353777991566357799320472843392497423571910364557584981614939819424405598615400737 (-959679019218777223928421/246062500000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1930042869254297923950643133298575281492988854758779687375075119131281671447469700172497836659608509969359708207462673576054241154561665178591970380522094544436838468984115987154396332912064551542242982781284253472396360323697195599385954695757954 (-7642653885038759885502471/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1782479918230117702746166355137849238244748753490569680657535973391390146074776069863411771881266731767785550391159134130501848527190381783987720020023834498713753691666922736603854752787088153575371593292378185393382405337197742852855782536909091 (-7704829421755867854504369/1968500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2158003789393181463929802012746417416877655794454511370628094042707413655707836609136592272796576762084012991238683376950756771535647180662407865064607247365381346474699510963303876684823390699276948384633936218052104731100279525174817720604995872 (-1541818902904110215717073/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2135961261151002874354928261023314502660884791508074940637564980277895014607032901161039543370105053598071481550525466735300479366893926643731527510729430569786104292335539571892992028236675456014746938437522685599394216838125748718793517473292576 (-3848446772427368567564409/984250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2241128455472305413853531609360376583061828573209721838412101625549502181970972326862582859528075990552677763186703438256387469999133634916180047856233727613871150782817757616331287866578322829395017170930774530238810830837843975450742966630514977 (-7657156720729211782479531/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1117081623135488453991022785236896300711887201742465420395613360602051482093741900436040316278849509483836155194349134800150334517969547453732970013354743451280008813074934756346345712907729907607558840800447716358690037684110864289259237850226977 (-7612911587569267558187853/1968500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3025821774420969622747994512845299583806578331528769751632771306496077609040620047629818773801527971536546774296786700997119471333085991285315789475705881723838761011296567918783583578520698657479249488113126708768039566871087665351028336648130848 (-1911940518437662066303077/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2176681158288992156264899233749617192287451168812585786161206630043785317525577870066708122006072375857574924303754320088067375239763920739139214408333638506029108973924864604112225819479861584095589593025338016338548538597351885455767646577123616 (-7637487798608863277066931/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2536657225408295865559847365370359947871993172582509238146775121233405086516293756569680572155677613762422071333212843792346038608722377980692385839502803316169304792167783333109290462004526062663385114236083385694790198221664300903644484074705186 (-1916718862268740659957063/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1272489076389050296000951591999938753135304807260045269890600090068904818183080003350549011095507033275114824121593119123272620410620246080992403703464286639625407256164935558366275673406218695651113581210284368804935580054878388677990123280650529 (-950600028638772237966381/246062500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 947581946504388890746857639490044603871675055758904512135719647461241032832942714726603327723338685784499145962393113128259866691082211467395141431233236024783947386862940325307599427771382798061471676389592121281726060552878406788558037895029027 (-7706972700010133153806647/1968500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3259271095564466039071168852205580849696649159606498300202678326890233342874400195618388061185650549070839954182917246957732661902210286351079157316919458471968902430222810835839796696351771885011080266431665471215034985993893044163144198334198031 (-7705908208927536978499077/1968500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3245928737294381917299569930463843838376134001330904773004717048834771756887681418710955120506632203640786702645458023478718016038969569358511314050512291386570760997165965231681822496046979113933501062142810996654211435739326100442601745368502559 (-3792179299152613354226799/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2878431748974210534988352215629707494594349665910938642143533531898412276442809905539840566730105764869282653369338500639635179558884158148143072710255399423900622398867009438099499133399245982204411181544674414275882724922540362312515547473473823 (-954858578423918401514331/246062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2687619900056783499837119385384614759862689366819872387118992351303949243240149417368398711332023558969508218520610227330374056984395635894532957523013980414931471743804353502842180144529149878625428589695207973868827495555709642089914744514117923 (-477602890001094856407903/123031250000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2498169498195576174151800568239571297911453136846022940927019263676444505500952400131481483376823066125187679535003531925654505363269412618833649762027704996603414254765360189875168118659374644034230609973463501005061006910308031558429485527703839 (-1914887554941341921314419/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1857485859986307920678873055646645097001662296719724079356396025460509353064303341855372054103109792871576905015872097812141669740011041223063318199636707321950118224029404788061118287785189583591044745850268907603911049817099670203009259594805535 (-1533499660466937574215483/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2635072820693924655988512561179502151734156593940671234022208386917034949927459694647016056783293018482449860977255549190972287626947689611872485891003989034554715457718208422709006147348685925763284738273925044961389472835662074910407393081708831 (-153202035362206180933407/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1978403243008180869529356969623937301410431770489263160923390940210645416815057338116207641255891107769098049777905130765753861500973611317033647876649334114641608800385490822717048668672213768242603049166838129816857834212969005912478778813079839 (-7671442483573571078299719/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1400110731172281060309567008225773817022554477571668393871402728988430354016200529343593123053984232676273110232434152888761744630897864070159603671279660800775650860806716642087645868533507513299766915582911548475770751893854161562754112060272931 (-3837045413838305888343999/984250000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2996797574598251359186319868800261581916847169479381687618205751795562021430042573116926116101267349853953589996004998151072782876857327039543500312957286051431907113451161855649560917370159044237522278375524196653693157786742040814337914015666444 (-766253187371949636256851/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2474118673403325406184819668215389377425536176351132576874887605131151795701160928446315155475744715609678987729378580620366898365419623476459099267562239330879622261332099015653719527344339693119343499383826334188173682354943927001986421517537548 (-1509166413952355499544581/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2512261825760840205481662711027839955757732079935614743616814993813206137760697801620874044296242229282984324447215275845771988300784307204076171203684805273646199296781915850921680199617762901686575753149040481316360098529461902722863511512928387 (-7515090803528787820427691/1968500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2975997693358275528324654603876013122523068323609897665262678317056815908216422003626891271433482548683503483909133295881702928501133210146556860113642679083182470508949262341715597448443418360620697579654821333314665371913684207795989961618575652 (-760264666698665376825891/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2426869227319664633043161981730882061153466508601661362367433740692222535354290393707044788586912735351761699855826441618142484729256427237977569120440128121903023446754782460316525750517573150876949043889881241996397758020849441112318507974480165 (-962218622285022469163343/246062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2104139073912681847433848086245938747517039156722726611275485457194276819850210955027639674509417216586115089918640669787934060150135785644707362863977712502479648126811974034048691482347782599218101529365548922539132522101481773455818787264221455 (-15061453987793551371987/3937000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2061778350332508275844253222810393942628965394225592329915991204677059568066912377266350465322302114045489575641043159583394397229272460745058023723220394252205904263899566755252643290754064557701422288845387443913865404399284422524417485648253199 (-7687589633810619561009669/1968500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2129316871284883558770612269696284477464626552274979121484535853588463555698722934294983086003345933083867729879160723735637424117256683660722329947757853295601688539715539574964518315053923288984498524964719003955453012817807961361655259466387727 (-191983786955549196785649/49212500000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2375047997793528768052687206659851649431373422470620951063653353801061559582756989457072580763119749840374613399810273497217460315880487846490154015055023963095312524374789318792129499291651421462970286895182441181617715247330729007794627610964260 (-758946546317458012315917/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1625823149959921152525533971095181034603892108721832392078045077799099606960126352341555002312257933264854456398303746973731826171372248068449959468180884738493696946015258899278629852941394391283433146884376171535387069804887582542290109185102117 (-7677930017523388333443861/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1293437920029579564613403299403642768924541026404645163604854385774704571605470756644528689789293893712092141603726241699062619554379978427094065827822152758954138466302033867167497374791929807825478709610601827969945425359151598416100230240489743 (-7448576466600798374551113/1968500000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤493) (j : Fin n) :
    Fin 493 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough493 : ∀ j : Fin 45,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h493 : j.val<493
  · let offset : Fin 45 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough493 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 493 38 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399088340369983455357492340334242497245592747900866213589473795646010721148486853945851932959953346862868903910184656095504459486313916311048952194090689733850961506548967320419715806790603962833542470907635642847310914438457454747314084872016128 (-385329787044225407083179/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399088340369983455357492340334242497245592747900866213589473795646010721148486853945851932959953346862868903910184656095504459486313916311048952194090689733740911165295802104119909249763892624909714563094047467787540320819390090269868441194811648 (-385329787034307831327819/98425000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3388016753577471527367725042225286967326829247102032221080628588491893373965968649173820043720607957556676203447393418143825784477584276174783992098760224630232133021689990535665491188557537049402014870198868468030509743717607550621051218435854592 (-24004667044445804643171/6151562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388016753577471527367725042225286967326829247102032221080628588491893373965968649173820043720607957556676203447393418143825784477584276174783463780923827652712950667977948337465363205325218723332224612557054105662435453133693558624091052727423232 (-307259738194366001743791/78740000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 493 38 4 :=
  .leaf (decodeClippedLeaf 16 3353077321685641694263581000714027916878844518836315121639850923002973824137055867286921542855652388360964447582555666569692361440712553057240591081496259944681764126010215417358101390248789702904678943817556830350572910358821297131073515339469056 (-1520455375877250773603133/393700000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 493 38 4 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 493 38 4 :=
  .leaf (decodeClippedLeaf 16 3366014363656546918306238303203957055093135307786365652898853803164423569549362613318210648192291242186831639962246268955653076340155115001477976464012191808580129821173318446089409104526809973485351487592144709749850816736150226622296329105789184 (-1526321709702598603092171/393700000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 493 38 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 493 38 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3381903226219775256765396340085775966830126004525949858416067913007731313770387144417365478945172578016752466281407289803050550254050721519271543583395825804179224104799072524676823892704883763521051005269301898016515374530882790494326638512009344 (-1533526526876050968309927/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3381903226219775256765396340085775966830126004525949858416067913007731313770387144417365478945172578016752466281407289803050550254050721519271543583395825804919312019555398292003473145351860577086482080869902421232064753233837507092041126238843008 (-766763269900797524984637/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3398276848222888228781732808036646125866730507109640314730622903613463482196385579947238985253485078399964251859130632909696166022368776492294427797723590724360139995528319642690250758574136492003227183244994797122573506876210646815445021811970176 (-770475569606413773657477/196850000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 493 38 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3395016892432357658813489926370529651358019762350841602277891082100929851607268706037760121331759982363282774260304915686732564982512969015273104611322201520744234069276071318165660364467271223435454688540436803145942022191113501045772390274945152 (-76973646588325289769531/19685000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391039369729281687414408865668111568106213756885924482554353694795128447517494485942347306458982638687868324205853973880894180930884565608662381722421421922802523848438235155686057386064336572760784666700693250666974802061133112345649938014478464 (-153766933358033569910649/39370000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 493 38 4 :=
  .split 0 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 493 38 4 :=
  .leaf (decodeClippedLeaf 16 3344404683320014557584750399369216162845221549683364728243393412265043100219707616489172763008252831923972384032048094813498062553790212784908970861747836665710736624565358215903764200350423524618055515066335076095961483767908063299430236897759495 (-1516522776828137685130983/393700000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 493 38 4 :=
  .split 2 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 493 38 4 :=
  .leaf (decodeClippedLeaf 16 3350582338222764196263277550727385846669185685182707862894200569134826313120924001398024954563481221509155178542351948115875934656180634064715760195652816347490152057966460171792415296301468396079786474992370303055496105854445831814613499210453255 (-303864805014262478860323/78740000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 493 38 4 :=
  .split 1 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 493 38 4 :=
  .split 0 false packedTree4 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 493 38 4 :=
  .leaf (decodeClippedLeaf 16 3328021580233879677340731409697100551484132889126209824717844137484112026189243063412649177521895405066196828965738357971312494687349369801738658965226185966073890054752278443516721281575393651281654223825009166331401539570782538156282597582811266 (-1509093841220517344102661/393700000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 493 38 4 :=
  .split 0 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 493 38 4 :=
  .leaf (decodeClippedLeaf 16 3394262885862814341814877070209910196893902471804241031994848411554157764336857298629664533523216131295887071569045569604089903838589471817713821269589473821520666290073998218140351891960496009855526684346236831371669958322516949942773177542856969 (-1539131004245196177781731/393700000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 493 38 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 493 38 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3400783110007052904423138689191911438581667220998750900612975046965975257152867211446522731596402477781379666931003574660790803079342652295304922463528283999410514407502830915083428818490980219587753737245980655293983942805550852296572584946389257 (-1542087613699782874217733/393700000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3337900139428465844790652205253230138979299091891534365211462997020088797085852398987139535038599975906433094526574644066040464367667316016058329212785341165507356326300961044595878836420200348697792535758026508200953272257019952163257004945592449 (-302714653270556611463037/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3396711453693975699008909225402343180992296747597401427549606968284874497057895666907776755140604214959973197051311030413287044034175045341937507154616408607108674214731221597347684569136918151811431443116486152748169284287674761216865577936179467 (-7701206708202338580400953/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2839493487989437879479407157437917691718006508220577561460321209546600996690409838160759113972823760608566849466860980243644285733418965862507629203627094835301742040113344127787050849344039878364067860393268041407993827297832024802473805085724802 (-1919924447720405521995393/492125000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 493 38 4 :=
  .split 1 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 493 38 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3292957670056992982724447224333027866293408225274005979322974086666594283589507307372692686444059461795627117453236359849470833819148898449625912216405122878632398501200093118234592782153791610339193759008456061111492562571336445057007871255466249 (-1493194114698584490017403/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389025707511345973044419082343835253382480078069561240642529470686331949560763467271571751840215503620159325100941679782848411262051010646478410967311924931069054497371410387622703383568703916624221803780765626853439512343245614409577233495818505 (-1538937723057290690986719/393700000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 493 38 4 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 493 38 4 :=
  .leaf (decodeClippedLeaf 16 3391426531317290643203508015740327697588829900793859258638182449420459909916353076366097597869007939103066217822068127964299545468449310181497518834947824707673580550810113605336838535575895991066783757762032398657278203410471943811352515561738505 (-768922438056673485912897/196850000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 493 38 4 :=
  .split 1 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 493 38 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3386406323904205433276516216427295108868077831848704217033912781805855184896386358926875283304594725656681728007022985119682331140254710583712608602357176813026941817058152810817424618366431382792178405969817821748924867022190169988668489002995978 (-1535568468487830818109177/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353762199699306050200778146728216634480121806801893378227608215519333272244306416453995476698589576332315176625178415063731604562831057415661682518684167914422476975433047832429055407420457452812846689790443733910727077876063748735210726227529996 (-760382974332751097854113/196850000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3348568467629377538439004970952899944567366044128771585243351256525121248506953280679671588824766520387730469570500282604443165371050842470470048191357348447027867041465468917497035211752159258784436513701199289688314488375130888583251141405004047 (-1518410846232247500791859/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400687856379002423481080700831408824303186290041465500440672219812662581802101544888476156611940569779355591654673493825703459945472737716485670440767668762033879167075611607481943017302156363640261053050760159051635303279293863426874704323145999 (-7710222229175372499517629/1968500000000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 493 38 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3331323627865518532001186976689292569079032393938183484002389823637419669264844635407616961929966024953411453959443020419433352972918514894428226742153723890496057603728422754959709369532455067121055535592555097926737620426741826552326435149766924 (-1510591181651095277683329/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3365584823711184500182809543992431959557205464044998926344789063879512684920865822664031686909141872630574901037422743871594886154916185762889230930917092950484747572092986195414509699685680870520186806555526774739204468013436823444944367386206479 (-763063461729020409257847/196850000000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 493 38 4 :=
  .split 2 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 493 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3375985076894349417816954941146585589322108017572541466505859401163882721391931192983710535786728926348771237249689031768795259217968443891353084413231662183755717753779510864363726949871643472893788177970295319162860259339413473716833510266327312 (-1530842929152776977073421/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3133967982330955465125086397892291774598170121531105682128465812235551246072537111532399963991186206916365268752379216541473617215456016281742247100218280959112303490060216658888743958260750681214870805019688745321885115451290375974421518936002834 (-308394779989058308246209/78740000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3234153987542376995467696303934465377796988783239155900286895337543163833825234568984828053146014195714422811617445317994268645015704055556118400823770743351670559462180792393883930842757992346245891808300267390626498800558730118332893266459259011 (-2425810115092186072617/620000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 493 38 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3378438984346443177031611465819122322159669500859301604765950941117561169860535638520212726090640612115763235226957949082519644812177109146007345260082380649981477865805720005061343937551737205209367574190628364465388413941453812317378895538245908 (-7659778515561275918533779/1968500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268641140517750798273263261442788448267182228582618307573938839696414617624802341647953498811289649443206497058428789516401253411801593134965535695691119261024810442701721505040100010787834839570105868436490274874789654341001310475355984720560407 (-190627137319429652891259/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1996231091237083434556444866752450139998874396131961367594633794140365750422721970293030071775056220268409556409837044008537330168313562794050880935512859880668421214049049933722399559191239460502009050330999212765066294376901494296044996087337241 (-7659739405731758667053829/1968500000000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 493 38 4 :=
  .split 0 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 493 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3110226829505863249086413321464590464226747612859636243335036364475986064573049050710396172187407095607513607549409638931489089723286268406016635273668140823280436696438979888614826219881327422263146521149349154408616966490752933671605488432562307 (-1535703618445513569502323/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2177363431609518779742763280192812745882249325280766422710039889225529806410785632799311343508933006845441227606396571156149330687326008266343089468024844954398701352782523285609923187934177925532761583383571106993718962119894058903510544657977473 (-248490393626743754785911/63500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2870421952918302201810142131820788934730700027683548153676727205448380667935830148421979035973942931973519018499791002276775909661053135435765881749443123834269114375428333045783150997743410129274107376828972750492384560306933827526438220153843843 (-1527742063169635576305501/393700000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 493 38 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3258982156954685351456524478226080333685726872361633717142449510507942461853397257581054663318810652255522807563072987896172994818310416651369357741938722575924404411198078945119188051593161426718023446581933137371204707330225754851386636844323095 (-7621345667390744247826773/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1972250853628868750940218442336291826993243904602659103757703345824734609182624665795006064656292097198440866044398523629030158411699155330053951832933423274064416680056165743045057297448026406230271519315503494404066804608989471896847738796081436 (-383124044046166133173791/98425000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2451572423555219445941200602301346953951452114364081995524948917794714097011494715802748320847407008778624276900376640243131752844244574729530142814812220235254498667913542681421022815810382849578986585403923682841087905623022816597162844297806110 (-3818084510937129945457239/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1484772244343526559511221991110223786241137567721621663654415469208635368720269627794232584251362377654085902606268207130045401853198655030248104307396607404503768215726060734535967018866580652467194835239861795267164643284882325396014782804033822 (-7615568888919560389586751/1968500000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 493 38 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2822212755554139658455631546459364661452077733745327495206201376078823198128717682995924000751507831263820006471516340025327413021640175448907208472398519433277678136218458539186098065050152716372441108077275563856396376213533369532479677040734339 (-1528313511639099375473721/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2381877425060160384190745771111798519069134726758796241909728212103015405328027665921138405808519201715674892935402407428332933779582631942371072381137963234237927756056265888769930230454836257264174659007498087999582318671588919320031001255170325 (-3829002905648792175946647/984250000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 493 38 4 :=
  .split 1 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 493 38 4 :=
  .split 0 true packedTree29 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 493 38 4 :=
  .split 2 false packedTree28 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 493 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3341422153395595118916278115469926273575503687594839334038714777202147326599069716072172856448679324626249814000171009188091402843717530027072968748087648471753431166325456192015751274652137269065154691799386594876439151020014906989879613663781147 (-303034072497574806227499/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3081848307065085174515893351548935339609441744644800107368915996936141546852101172499285550607886690579878832916757448339421355343339960076666882155831663114025180299342921909742449423599403772001105735738260292628726817769670650996277513938682130 (-1527001939309557895746261/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2757650461168790529483118935962090198499997741781002451173404637112254066642558246175915962373422101524840916103284671219433291140519411530189229087816484808955329879951219153606997950648781899481318809663477486192193156155292167116385738381172867 (-75231519480301772339013/19685000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 493 38 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3359030634368429028443740209984068629232579432025840388315082714510388543818973020709586307935248250766460447286494515990918905729950967296192722967825490950775141634331576967996869697866518059218227228962982766423890087112560877173431123133456661 (-3807887277371085241940451/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2972045931070332815346625017458316249401455262077247003069154507341246633257930564769231047145457670064557461540588514161257129249247898625536649319793931137267791231608654190780058475766081109004172642540554499461405943023253196898140973512659220 (-1924078259351168024994987/492125000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 493 38 4 :=
  .split 0 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 493 38 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3365972844847929334837263199868017907139378119151544340292926360263025555720786890049908135505788084419390564272394387448898263458413278237523778192627457577264394352039141203158509794051906773477289226555642292191692514063712109912838654989803795 (-1526594087354974955985627/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2509622594391988506031794843380293575833116348174227620765508839050503982160955413889708109211392388082747475272709294040055926055003935726122204046341128442519975344393985987130148003941236754242918902723441315736961549139976963433383844045644051 (-7679915410317381177591297/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2721570981137458500920497765839761050820107052028979225133652384065424637989071766513174566460835051079743772316428789829668403815064302472886694144698560497374090383298843226608539878656970183594288866543391235297911160811880556959053920758403203 (-1509455425763155470374709/393700000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 493 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2759746770299989635420579641685812883102343518265857570825927857147070410367339812150003822939046819961451524162180906282648629021069865515321224731310680982987695154966610322451281330128493696720461471793450634348950532046574353156460793156178204 (-3846092319617485281358659/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2291288385668192843787891866059852339522607679379275725457355307777789090590663195714544816493712195207058493972919723760896955895927457659625440385955970504292529714768601542540628997978055776728804254617289489231489580865821162457893106380235038 (-7699924077960497155953303/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3116676909263899577236271221214557639858932243935402409554388310929668159793048400736036296165563366042228249798034591957941306818887256437439158546769585359909824249143714939468767690115636961365496276805718957433468489153558318326580481686380675 (-190577361617237809018911/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2281885964379204684445167513760364017925413190676854346681021429214303809737324569154893002599029716464849543594130458027828586537867671458942277196619757704682835962102871913053071407435196275938404266799625688479243464898728710825325269339259157 (-7669020202235407458733581/1968500000000000000000000:ℚ) true)))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 493 38 4 :=
  .split 0 true packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 493 38 4 :=
  .split 2 false packedTree37 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 493 38 4 :=
  .split 2 true packedTree34 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 493 38 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3309732701319579120089468742877044939936351790799381432109528903560001703432634057832763959264073480600589950055073510458094229251747476273173158670782263466166699187676649448056030119172541581711680172402538197695264144803556199315084146584940831 (-1533863550733000895099787/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268886554705198420899465392920858866470293619591186140919927255994422750784375051812633470501794211214116044614845287906751760590920685485908420618911974846211049166019932223958336568669450073957640325425891748636274388242396079921113830439227680 (-1910344070112413927411481/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1786202467521929567948084772569036916333897123923219149606996188578933352448835022277513665171511411573550830267750973390970957802764055617774089849322329697495358799353777991566357799320472843392497423571910364557584981614939819424405598615400737 (-959679019218777223928421/246062500000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 493 38 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1930042869254297923950643133298575281492988854758779687375075119131281671447469700172497836659608509969359708207462673576054241154561665178591970380522094544436838468984115987154396332912064551542242982781284253472396360323697195599385954695757954 (-7642653885038759885502471/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1782479918230117702746166355137849238244748753490569680657535973391390146074776069863411771881266731767785550391159134130501848527190381783987720020023834498713753691666922736603854752787088153575371593292378185393382405337197742852855782536909091 (-7704829421755867854504369/1968500000000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 493 38 4 :=
  .split 0 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 493 38 4 :=
  .split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2158003789393181463929802012746417416877655794454511370628094042707413655707836609136592272796576762084012991238683376950756771535647180662407865064607247365381346474699510963303876684823390699276948384633936218052104731100279525174817720604995872 (-1541818902904110215717073/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2135961261151002874354928261023314502660884791508074940637564980277895014607032901161039543370105053598071481550525466735300479366893926643731527510729430569786104292335539571892992028236675456014746938437522685599394216838125748718793517473292576 (-3848446772427368567564409/984250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2241128455472305413853531609360376583061828573209721838412101625549502181970972326862582859528075990552677763186703438256387469999133634916180047856233727613871150782817757616331287866578322829395017170930774530238810830837843975450742966630514977 (-7657156720729211782479531/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1117081623135488453991022785236896300711887201742465420395613360602051482093741900436040316278849509483836155194349134800150334517969547453732970013354743451280008813074934756346345712907729907607558840800447716358690037684110864289259237850226977 (-7612911587569267558187853/1968500000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 493 38 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3025821774420969622747994512845299583806578331528769751632771306496077609040620047629818773801527971536546774296786700997119471333085991285315789475705881723838761011296567918783583578520698657479249488113126708768039566871087665351028336648130848 (-1911940518437662066303077/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2176681158288992156264899233749617192287451168812585786161206630043785317525577870066708122006072375857574924303754320088067375239763920739139214408333638506029108973924864604112225819479861584095589593025338016338548538597351885455767646577123616 (-7637487798608863277066931/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2536657225408295865559847365370359947871993172582509238146775121233405086516293756569680572155677613762422071333212843792346038608722377980692385839502803316169304792167783333109290462004526062663385114236083385694790198221664300903644484074705186 (-1916718862268740659957063/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1272489076389050296000951591999938753135304807260045269890600090068904818183080003350549011095507033275114824121593119123272620410620246080992403703464286639625407256164935558366275673406218695651113581210284368804935580054878388677990123280650529 (-950600028638772237966381/246062500000000000000000:ℚ) true)))

private theorem packedTree47OK : packedTree47.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 493 38 4 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 493 38 4 :=
  .leaf (decodeClippedLeaf 16 947581946504388890746857639490044603871675055758904512135719647461241032832942714726603327723338685784499145962393113128259866691082211467395141431233236024783947386862940325307599427771382798061471676389592121281726060552878406788558037895029027 (-7706972700010133153806647/1968500000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 493 38 4 :=
  .split 0 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 493 38 4 :=
  .split 2 false packedTree45 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 493 38 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3259271095564466039071168852205580849696649159606498300202678326890233342874400195618388061185650549070839954182917246957732661902210286351079157316919458471968902430222810835839796696351771885011080266431665471215034985993893044163144198334198031 (-7705908208927536978499077/1968500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3245928737294381917299569930463843838376134001330904773004717048834771756887681418710955120506632203640786702645458023478718016038969569358511314050512291386570760997165965231681822496046979113933501062142810996654211435739326100442601745368502559 (-3792179299152613354226799/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2878431748974210534988352215629707494594349665910938642143533531898412276442809905539840566730105764869282653369338500639635179558884158148143072710255399423900622398867009438099499133399245982204411181544674414275882724922540362312515547473473823 (-954858578423918401514331/246062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2687619900056783499837119385384614759862689366819872387118992351303949243240149417368398711332023558969508218520610227330374056984395635894532957523013980414931471743804353502842180144529149878625428589695207973868827495555709642089914744514117923 (-477602890001094856407903/123031250000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 493 38 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2498169498195576174151800568239571297911453136846022940927019263676444505500952400131481483376823066125187679535003531925654505363269412618833649762027704996603414254765360189875168118659374644034230609973463501005061006910308031558429485527703839 (-1914887554941341921314419/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1857485859986307920678873055646645097001662296719724079356396025460509353064303341855372054103109792871576905015872097812141669740011041223063318199636707321950118224029404788061118287785189583591044745850268907603911049817099670203009259594805535 (-1533499660466937574215483/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2635072820693924655988512561179502151734156593940671234022208386917034949927459694647016056783293018482449860977255549190972287626947689611872485891003989034554715457718208422709006147348685925763284738273925044961389472835662074910407393081708831 (-153202035362206180933407/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1978403243008180869529356969623937301410431770489263160923390940210645416815057338116207641255891107769098049777905130765753861500973611317033647876649334114641608800385490822717048668672213768242603049166838129816857834212969005912478778813079839 (-7671442483573571078299719/1968500000000000000000000:ℚ) true)))

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 493 38 4 :=
  .leaf (decodeClippedLeaf 16 1400110731172281060309567008225773817022554477571668393871402728988430354016200529343593123053984232676273110232434152888761744630897864070159603671279660800775650860806716642087645868533507513299766915582911548475770751893854161562754112060272931 (-3837045413838305888343999/984250000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 493 38 4 :=
  .split 0 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 493 38 4 :=
  .split 2 false packedTree52 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 493 38 4 :=
  .split 2 true packedTree51 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 493 38 4 :=
  .split 0 true packedTree42 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 493 38 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2996797574598251359186319868800261581916847169479381687618205751795562021430042573116926116101267349853953589996004998151072782876857327039543500312957286051431907113451161855649560917370159044237522278375524196653693157786742040814337914015666444 (-766253187371949636256851/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2474118673403325406184819668215389377425536176351132576874887605131151795701160928446315155475744715609678987729378580620366898365419623476459099267562239330879622261332099015653719527344339693119343499383826334188173682354943927001986421517537548 (-1509166413952355499544581/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2512261825760840205481662711027839955757732079935614743616814993813206137760697801620874044296242229282984324447215275845771988300784307204076171203684805273646199296781915850921680199617762901686575753149040481316360098529461902722863511512928387 (-7515090803528787820427691/1968500000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 493 38 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2975997693358275528324654603876013122523068323609897665262678317056815908216422003626891271433482548683503483909133295881702928501133210146556860113642679083182470508949262341715597448443418360620697579654821333314665371913684207795989961618575652 (-760264666698665376825891/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2426869227319664633043161981730882061153466508601661362367433740692222535354290393707044788586912735351761699855826441618142484729256427237977569120440128121903023446754782460316525750517573150876949043889881241996397758020849441112318507974480165 (-962218622285022469163343/246062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2104139073912681847433848086245938747517039156722726611275485457194276819850210955027639674509417216586115089918640669787934060150135785644707362863977712502479648126811974034048691482347782599218101529365548922539132522101481773455818787264221455 (-15061453987793551371987/3937000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2061778350332508275844253222810393942628965394225592329915991204677059568066912377266350465322302114045489575641043159583394397229272460745058023723220394252205904263899566755252643290754064557701422288845387443913865404399284422524417485648253199 (-7687589633810619561009669/1968500000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 493 38 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2129316871284883558770612269696284477464626552274979121484535853588463555698722934294983086003345933083867729879160723735637424117256683660722329947757853295601688539715539574964518315053923288984498524964719003955453012817807961361655259466387727 (-191983786955549196785649/49212500000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2375047997793528768052687206659851649431373422470620951063653353801061559582756989457072580763119749840374613399810273497217460315880487846490154015055023963095312524374789318792129499291651421462970286895182441181617715247330729007794627610964260 (-758946546317458012315917/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1625823149959921152525533971095181034603892108721832392078045077799099606960126352341555002312257933264854456398303746973731826171372248068449959468180884738493696946015258899278629852941394391283433146884376171535387069804887582542290109185102117 (-7677930017523388333443861/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1293437920029579564613403299403642768924541026404645163604854385774704571605470756644528689789293893712092141603726241699062619554379978427094065827822152758954138466302033867167497374791929807825478709610601827969945425359151598416100230240489743 (-7448576466600798374551113/1968500000000000000000000:ℚ) true)))

private theorem packedTree61OK : packedTree61.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 493 38 4 :=
  .split 2 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 493 38 4 :=
  .split 0 true packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 493 38 4 :=
  .split 1 true packedTree58 packedTree63

private theorem packedTree64OK : packedTree64.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 493 38 4 :=
  .split 1 false packedTree25 packedTree64

private theorem packedTree65OK : packedTree65.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 493 38 4 :=
  .split 0 false packedTree22 packedTree65

private theorem packedTree66OK : packedTree66.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree65OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree66 from rfl]
  exact packedTree66OK

private theorem numeric310Signed323TailsG2S3Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (127/40:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323TailsG2S3Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 2 2≤signedPair X model.core.signs 2 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323TailsG2S3Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 2 2≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 2 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG2S3Grouped4Support16

#print axioms solution
