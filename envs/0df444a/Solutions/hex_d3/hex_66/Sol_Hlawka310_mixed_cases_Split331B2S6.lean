-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B2S6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T21:10:22.71216+00:00
-- url     : https://prove2.me/submissions/877c664e-23b8-4a24-8c69-6fea845335d8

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

























private theorem receiver310Coefficient21 (K : ℝ) (hk : (887355589/778100000 : ℝ)≤K) :
    (0:ℝ)≤(209817/1000000 : ℝ) ∧ (209817/1000000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (209817/1000000 : ℝ)≤(2*(887355589/778100000 : ℝ)-2)/(2*(887355589/778100000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell21Anchor0 (p : ℝ) (hp : (⟨(251/80:ℚ), (503/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (209817/1000000 : ℝ) (3/4 : ℝ) (534021/625000 : ℝ) (726983/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (209817/1000000 : ℝ)
  have h2 : (⟨(209817/1000000:ℚ), (209817/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (209817/1000000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(171/80:ℚ), (343/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/343:ℚ), (80/171:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(503/343:ℚ), (251/171:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(674640790821/1250000000000:ℚ), (5406839158897/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5397126326568,5406839158897)) (right:=powerIntervalFromScaled (3/4:ℚ) (5397126326568,5406839158897)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1132408854461/10000000000000:ℚ), (1134446771803/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(11132408854461/10000000000000:ℚ), (11134446771803/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(5851829980533/5000000000000:ℚ), (11708517973769/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11132408854461/10000000000000:ℚ) (11703659961066,11705372552168)) (right:=powerIntervalFromScaled (11134446771803/10000000000000:ℚ) (11706801999688,11708517973769)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(4270395289311/5000000000000:ℚ), (8544335731957/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2023922372463/5000000000000:ℚ), (4055129369173/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4047844744926,4055129369173)) (right:=powerIntervalFromScaled (3/4:ℚ) (4047844744926,4055129369173)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(424653320423/5000000000000:ℚ), (212708769713/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(725375015649/10000000000000:ℚ), (45436378539/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8544335731957/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(45436378539/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell21Anchor1 (p : ℝ) (hp : (⟨(251/80:ℚ), (503/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (209817/1000000 : ℝ) (1 : ℝ) (7562997/10000000 : ℝ) (793423/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (209817/1000000 : ℝ)
  have h2 : (⟨(209817/1000000:ℚ), (209817/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (209817/1000000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(171/80:ℚ), (343/160:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(160/343:ℚ), (80/171:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(503/343:ℚ), (251/171:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2098169999999/10000000000000:ℚ), (2098170000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12098169999999/10000000000000:ℚ), (12098170000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(6611136560317/5000000000000:ℚ), (13225708596043/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12098169999999/10000000000000:ℚ) (13222273120634,13225708596040)) (right:=powerIntervalFromScaled (12098170000001/10000000000000:ℚ) (13222273120637,13225708596043)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(3780515776293/5000000000000:ℚ), (1890749024159/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2098169999999/10000000000000:ℚ), (2098170000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(396608239317/2500000000000:ℚ), (1586845152009/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(1890749024159/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(1586845152009/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell21Anchor2 (p : ℝ) (hp : (⟨(251/80:ℚ), (503/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (209817/1000000 : ℝ) (4/3 : ℝ) (1545621/2500000 : ℝ) (801161/2500000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (209817/1000000 : ℝ)
  have h2 : (⟨(209817/1000000:ℚ), (209817/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (209817/1000000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(171/80:ℚ), (343/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/343:ℚ), (80/171:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(503/343:ℚ), (251/171:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(9247547139947/5000000000000:ℚ), (463209465321/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18495094279894,18528378612840)) (right:=powerIntervalFromScaled (4/3:ℚ) (18495094279894,18528378612840)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(970146299131/2500000000000:ℚ), (3887568815411/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(3470146299131/2500000000000:ℚ), (13887568815411/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(8087365363711/5000000000000:ℚ), (506059945581/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3470146299131/2500000000000:ℚ) (16174730727422,16181966473728)) (right:=powerIntervalFromScaled (13887568815411/10000000000000:ℚ) (16186666063002,16193918258592)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(154378944001/250000000000:ℚ), (6182483138991/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(12330062853263/5000000000000:ℚ), (154403155107/62500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24660125706526,24704504817120)) (right:=powerIntervalFromScaled (4/3:ℚ) (24660125706526,24704504817120)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2587056797683/5000000000000:ℚ), (2591712543607/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(127803870879/400000000000:ℚ), (3204643820393/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6182483138991/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(3204643820393/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def supportWords : Array ℕ := #[943054150443072688705975042308374247153181053869597717724882040114349873131008883274733752741993486749797500562424414859787979007741793495218814143858480609775606893689077699817661598135663392404016336105438819821150939521441008115574851026962088208393136863853477891041473184686576765134018285167873649442364857197429309885041282811372910528799039812214953888057402093401812788342476198577814757185528986664038060,
  965348118508101240676404464286261853876430048279289392174479200744079648637868874822894749538755982438339169981942136450825926002570009381582652907331236810594450851453751756786596972322768146243754717776366684793888861359827803504616974652115990313016783405704114622887249330003295384279949726988064510983701056542124402914838887136659655281638783010571851211317754098137339919765009063282851482042742010128023111,
  403428977065694457560265243338644343215723661501427849859895051740359774551709761789732322936546314125443058693260709053825802207748111772134959801539149263446488076454783214185880516436825061253127198770251672087736394080129463220053904633656523652016517022257711034756392494524964517410526076661993104458799868870428691889517186525632344280625281421153709496094081228828953803663515949310404230220826216722499522,
  883319116925603342799271614629613800247377251164626884606746851858844444884195854152519681256927442686536356909668233907040447119313600523836074352990674866766855281235115599183018699866220213243961710047377324349311736605355605382302202589082037715672441342618607202905303810119473591037497217680802513819501832306404766141602593936169240412839679680286115485938523923155991101047920551803962892301497515592649004,
  389947567421042227158668866103262937157649930312439328342351988527078435937206919784469868518537510867911687172366537696608220548020434087508683418792352609256785001267473404722925679906232571651690205847025946283815024143730566322056815754537805886906298036986951439491869479638557706307865944164394345215884363446224933824083674788723557700422201405994748719615029639169800867916040225854240188729429474319569905,
  954036582086952150323202500861932620734935293390872184925628208205098066099910214338207047579388390558501323667530687410744203657655977126662873566325351474417393501374582989074400868538267342324884451823307488587084444028870294581453552178600574486834167878223894491957129185114364063376429702049977329712121924682980029386411893762702937563523040709702583897279339490826506761889187449364178771288702150606119492,
  961430614104287357362186406511012228624824096160437390020023932815328505408422292985976761845971939251133447767869695016130587137080593158772239717419414245364738895385893000546164211192495201952369299289658739886006867531197445324597406879186594912907124504163619531504101566456817734188801240580437719793105128617587898272333470835426324699486093539430990882509318540340467141362435316962529095365120485339034350,
  476455180543899784167315971968368688145358845976549993473342676722736689200085162458254300313945202930512956550168375640018825241595837677042968844169599053341313790325458281162593355407905422345071436523370555895893657615482171665282788139978890611556340997199420226905865266109961487515673796875631493122797620792891123242029928766864600254748580243496431664216393134335444878416878639810638050343783809040368748,
  464021540179116453481811506842872667660014330062614602761833077529561453450917381164281889949544851050857412879565768027528590525726273587310780288385208552348709802519308048522736810258409364913466289731093485705199296453714442857731478107551157825366309864839511557656666738990966258757094532127569522606749656474025596227199641714813878062788444000186501494459945215418685449712806811681234389758840553640917193,
  916325441371056283645275871478402397776382432657352999957516743163987321485985202359929725366931561150993495393886406592505198693629028612385859572549981861276602359516654239349969115575112502459687868583102707037722141355588955376459491192865276237385216752949047235954868962835310145504001583912366508744040747814936878027624115867402710451091628229058503789977627544747657854909343922934682147935897980587257398,
  992667116591346175582345542358851894753920949518623804540957580766021466677881886157521130029264802804942922214170045628043006927186303579284864575526090151943157084666147163224817400443657231191278633381819490365947901131561520036840646712543141862551302977593274714707118857433576187400568565713400274537815929081070286219517036275731004621977545618081739484513682894877100054743445237321551342020323911353935804,
  1052843127474522920129096740225686357216056157026004375279692894791185710622218706300375169180651278880669776204300050645549192136575774473286615558756416870648016692980752300207711274308510298924316729179285923553663850841099676023094939780401114116387434758933300396652561483292895251652117998041084364033469981446884749122879196551967008179947292481077770431760240824573528923116409716483625080873165268177337010,
  1044429930745884894058683418497766182041366713594106820396586323884595812647219881466484729441684144689441649319978474779844130287152759718850124656505832202636182221207780647166592984708465892557803579827191076475997851646850688928119669970680416440135036787066114347093564996293647194781756544876307983095875183792607585934232115161094323598282517095695598387358842304535514388100365223143952324427842272990421692,
  662999337521917335317712927099821134209081731093647599274371981397567735582691983886025967595319612023354212474281535061920263432127484084337623736652923092520847015446434692196351763384310213956543159424357810685568528634831037894470031660119218825234061985797370106343469584343230718545756994943276133870233487607367638159440691679968105647018444403565870816700307903638778551009011655885704787615538454701903708,
  1083838401694620005058027380605404896059189208802065995363859762962922124320363210539637249019822302982327362180162117891063034689363364777504679513227227082833890275159658785409236646236394356775652492940804723311088140616896598658108306338568336815546784378569651420191129478930184151945537769627065608038234701588200006403328470601898120114131874549003336566985788667658731385828349162078250901152148111277746296,
  554089848999311520247607605905336451386207575330553957705786924226514034642815031917528401966805833161981676664414665347411203716570231786849393126954662857511135993193299428302708883624716590321567585314527958896234868061299529584120019947120177279808704389611952616990528586184231409278807074982704272157626630529112236310123611458918681401277180260423827277554394599560027373101081608279637771850403694332896424,
  1137469933169343193915156212984121741282861671862387433986958109126535382175920180092665112224301758728822083448220310141647513317824137398245688317229200201688705205381163272103745670358691996232871135979687174435638480150627851852491146927035015064823657362185653546599139092008241641861165959932587332870240770723312045059203831761691987412179542582020737106802284601421761258178205726961196896084154692397677956,
  1171407373778951863082941085927306444080480176310095683929651531813694840480311436212304057266781571566688174612963629810894731435976807555617790198754001373518102187012770594097592513272065693156987835868211672296084946683857285908239115278895561304019930611275007697009103435631990997731179585114346280447210312928172372909213773479165171197086395700100441441907211892666758448718326209159929786419252408759448319,
  1085422189065839761257656507251809440347828169191682425648559624692563224664339862581747911429099345677631379864438729166850773274908420232307541273015824960632048834947352460356751777632864816141444958972791682316613714315809187048002192687337503516752803215173136851220495625047500074511432832397615610943721929284450917943291039455272587716619323631693365977002432490423861540138807771868049977602087483340804624,
  574044881422920824127583470271972528698978032406800183817166924312216143702331008276485066350858642069078993371745738726158990091511872797725139158933883853361925638265709532521075837885492031361716209266310939173641837902912604767324132411896777496559626789342713821544150562457251377054094117634167545168491299181809441906644972712574568951572418404936865849393571177864421998197683673824053445332808552283189454,
  1105705427776874789145686750879742326960383189575763061811099769385288294241821276818622075018733817224404347534233168379020433267763646299425260801558479729667666861410838366380944394095502881861138371905806264507948553407341016794419080464654855814001039799661105376771558061823236178708766377055485948899993397632999890182750379299314806997801635778604703368035272883201917997138446085834935934662168682484701895,
  671757032737450793844249490991499619128662001822603148202552909586421212410960159574847783285477931149780574845458149225606429173630174157414534181272761580927799852003780068359549110398362490958954815295901716853723733740603794077029813321931746928909369809912948377910473701675532565759870657193438419660520138906490590277815058477068866485053205355734811074230849489253766961651629878394444069767187739433720517,
  687490024777513583987553334011726419492529489448273820217214547594446361445794667497152961132682570734338319624707792247420225919230933559464472705984114509590380042992190641611536247045247261030358264895939229350071016173008719503091620350145148002111892261432713199451438097686963886718772665363693056624553520409647828273558468405276150005651917713919487300550968626835602998989542641023256237119539043522983739,
  564693447961510476223746941107185746906200142403864656026264882142175367177344407986890995754192675560906208059183804107303065413308552062157134147147333571547406148009599408631269070493137885199541814686602245175639653536367336933352923210353422212741066325933067426392708635809545106630828253907339516369137622441884532160722743774743673945874085235128306799945936159899230615416012936309137089442738408592193544,
  1003210101147275460621430130397271157507300570000136999348353477908246266520484469921691195879593043610956037423715055570273136770086739628515581321057505926597613130125486085262449080198640272090436156065829512912901047826410807845017419945597980164766892167716919455128891700880959483320269566889227137662799650138316349967388138001648129853449393066798807130136418165479232786051724563290329302821711973789330639,
  614929475891941162010695098525432854575791856246628085353780550122361818701295005772474501914487918563898450304341829697118443867842211367437952260315664481885531143249610671108680254450213442941208535022588875866069797135521095100062445056165699298647534124979925419026660578525008415271501732242987775092141104977393942008204061537813573814402953110525434589741227675885092624409765206513842504363829687523240207,
  614940731377124437778710143375070322269137779694101285469758573476590822113022113102346191311557473947624553456800827595624518541896177399581922593287822969641759776228528300147829944428608781690172261671204035434049939284856951780991691039345805169432536745631015929042488503147244055386457448227703262602667218330676244510808044874349629260214358886628734078531767413229625406385711848299321694729106756534257406,
  651272665799753168487915712801253881844293632512813354520670493289803115526566887968822457657592737749875765357349602096471650577884102682849319957697639986404884989985112439930678733356255228589799971296331209347948055391193339619213011868773174305967085605675168524996737451607115761619694202284190956722315526664684641125959394496951473617286575697659956558700808222041793128608988526726348903818046092756349663,
  819250913659539365974812983758808019373415050982753766373902962083244679788367627530556858822491283801749803540498836595416901492086287893740596036824495447975012141136019696620069870637095565011049509819569975671747076655962129960028982252291200468213034542477389633655360777347717004655836814223210372188122121598125248666853846836040954680030444575128822644919930570022273037064512846007116329083352203870972968,
  934389179844817411852379032464925947722250436768630455559272021656443388108863754389916156015812215985544999319362414669893156357604545841143457102348544585866218626549819035987420678259975915751846278555854219640424488757042152889445326817295204232880240390491216511862557881809259656230937529816286642506189385032682512215956915482908287323904995865072471947421771192803334517240349381620641182050229742561348227,
  1183458442787365535889100392285090937023278373853234761394269216130787589429229421443752995142951021006918443139653584440290582585692892935697274956496488622701226502428917647861942611031690102058938062005303849998496357227676505961942781958844157161992388854017600770304241339088969625786319833879808126559358393129935857505465629452964587626706377034089647323874383583985942198425016051929136242501417075420845838,
  979109673549300827402963951893994454178720406061654851724402745664244159279673651107313616945598222532675921317602941178644116106676501194220776587566004256975591958283245542368580525601313203252516772800321207396138526006837992769591891578878582555080252767096724704885912799843682512862605245038837668944564539166273785030019502761574772783889964808697025096511591642539187819633816717135025112438840112813655632,
  1078909712366178308240511966086671643651507610427249611990916968709421581489755360624877590586632112117726820210555083865808893490650920387930294916044087427674664866055946988317651193874883148447381052055747792373201208830296691422499591093961606033387027690034620119400958698005352172401116598546621402222657276267135404329012416685599600132271876750727836435563654855898357362067532954006846680103472500614293724,
  815069962157578774793594783335803513521545448262220747456450697792503365027795482100650516187469485902840887843825561360821300882102376255177944438344411291056997100553530524269479664281890970179187266210873175347246930993870902173490483014859573379667234026515746459403974254776622957855188960339399717812772731192220677012554416127202194188354148841148527544607687422011887571610493866786939584670925334840406686,
  613554546418088803592102563028918186108228497290124361632880132634785052398197284157812370732969912613416581074142780533283968925514144582365031845439856066030961540725030151050247291955649768906059036164937884143679606894907071597870378456478688185212582683956475202746269834701757842350706393589059702611855322858415916601271705419681027723382874749799957682935236046801505670665648482386876593971735836265277996,
  613523121146292369255965961972992866254389682889497643499227835188087749632733809754691215248570761849549155487416947857361947699041047309863681305906492277032292692573516267763185686668408156084435637751617303132541112494048101093839289722451642586181866161125815822870067944103738716783898667681189780370211938032533378627779757468437570134908645044933816898918131936381793513942140605325362803064952064962858366,
  952219847763807669444906047651504125040907254418196164126963016597890207307727408559289592285380017726839886651740375430706077939327893781170172947886164201151893191020555449664775132756001311397059859939425654550371452756919688158098711939222263068761379639178229884451216173410230673322909039151811325519942134636339893996463089484016212939537601060973167481893571218297366760976374539909404982250977289117363668,
  797196797209049038934109934497522854017632708711531992164187725136621547616715199510929482205794753094107083370156346074066309946421247826640517050692941014683259837939434973883646962550790183171888606711875608204510376499815527597910900257508962790609027880277272004544049803788435357778284597643871765630545344894870548443256909249050549630912644979587975701910305023530961395898192498201491596118010505246397148,
  2394094223357482202373681930947559205186006855521214696526654321876612317733780792579212749552621156921766106050268732112596523945917736112575496410554309801310467576473253166280840881592933804853001369008432700016159469859420045998862272064501178151818373041]

private def model : ClippedChartReplay 64 618 40 7 where
  core := ⟨⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP503D160N64 (by decide) (503/343:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4674707797/1250000000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968371275461/10000000000000:ℚ),(36303432337/1250000000000:ℚ),(233502179/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(2317026453/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(36267441663/1250000000000:ℚ),(-13461345143/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(993708760331/1000000000000:ℚ),(36267441663/1250000000000:ℚ),(7197941281/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4866478813287/5000000000000:ℚ),(308020513561/2500000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(-111946338559/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7988893299151/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433477855281/10000000000000:ℚ),(2019400544561/5000000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(138070285533/625000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4866478813287/5000000000000:ℚ),(308020513561/2500000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1778516434147/2000000000000:ℚ),(150227235463/500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7399221475419/10000000000000:ℚ),(634132183623/1250000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8250693240447/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(6507475299/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8516822944797/10000000000000:ℚ),(395715801583/1250000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(697332943371/1000000000000:ℚ),(329840312203/625000000000:ℚ),(247114899029/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4385847946591/5000000000000:ℚ),(395715801583/1250000000000:ℚ),(6507475299/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1438966789831/2000000000000:ℚ),(329840312203/625000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8678004648201/10000000000000:ℚ),(150227235463/500000000000:ℚ),(247114899029/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361440692077/500000000000:ℚ),(634132183623/1250000000000:ℚ),(196018017463/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10674506800889/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4131535110701/5000000000000:ℚ),(2019400544561/5000000000000:ℚ),(196018017463/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3793269346999/5000000000000:ℚ),(2019400544561/5000000000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1439238575523/2500000000000:ℚ),(71518301931/156250000000:ℚ),(964688500313/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(150227235463/500000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576084810359/2500000000000:ℚ),(634132183623/1250000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(440510528721/625000000000:ℚ),(71518301931/156250000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩],![⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(1467422473/1000000000000:ℚ),(1467422473/1000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-726983/10000000:ℚ),(-534021/625000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-793423/5000000:ℚ),(-7562997/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-801161/2500000:ℚ),(-1545621/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 618 40 7 :=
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
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3335348425749046083821781967899847418595121702009786435821650924949724708520511120930861290350629539059851623537645114488501533410940760256207765459910552625622706432069957265814205217372714236763283616864986411403682584644868222877958402673156352 (-747276515310513286222491/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334256069540896870763194122949903735987273619806258283521582438221372887451184355963618190256925519344316583829808964823604853660526321526341169302826702436815526646208866592971865091592518649395013720602003153428965738020480860605297593805644032 (-29881271168886766248111/7781000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3336077791921504571815268782070661303467118850720772599943992257528579749576031346559005068658966703315674642015515305685132653402527427667297455467906025376058573875011860979200040613811463947884859188136324848188944288775042022019413503203287296 (-373719964514030420224551/97262500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3336056485531636938747287334883844739142840820731742088729816268166342437756252399293260841343819270306390432219160675622484062709282726039566513582789356589308149353984679724065376280179674844355472570158345797836427750735283900786903200534290560 (-373717571751127621780647/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335380645803161094429132114160960809668160062986954804936878642426917509713940575692990257514650839296485662843689395261342134971123616291919411661686627886018440593682638912050249649058012360944723251022887396863830335518092023312203888601829504 (-298913489526685603281741/77810000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3327900435956038887812798387859496375620791430322478510587696789593687760351675355754756655645306850052922802688467189749541154853710794233585745782952255213670098941532095066856447289336820543983801993333217568531613290938261660507975665911275779 (-1491215630487058561773351/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3327330737472929420240792467162870113569893504847936329772247026476191613380750555649107649626761328912409869123923110724896263096364586988979644978029150473702927422962722150813346925066870884433725637688298764499636836836195054621301335037124738 (-745480165710374281356387/194525000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3334299020930740400323517875069174021675963943872727607698150856260026036541263594271645851154878556006415945410211069411276385877214097235732721967212563352927850127234737092889313541627940396412814361888238575578178399519494639960150376166293634 (-1494082796496383258477283/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334103642898470689476174731730554852973141936160197073987581359390017744493695645362199720649900701538489887108069514844217981248223102499325961932227012428518276058347850222540009614587319859996171279768680049190783420043774695116516603281514626 (-298799051301846307156953/77810000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3319592897427543174521898959749906550158825340499762294899051626946396245328250788232640259152045334627167436238731460362169204455966383112952240315959272090874990891051207880704583228550160870784032918914641164818169121569813714676734296602267778 (-1487493048535948275200601/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3321417511017533715518057870253483237724808200653424485835064650472739985508584880271154932443462490832812252946490691618364989674842216606534593066019453052317865910354985702304378495940889604070696429800991058395605499193465441319171192461926660 (-744155325944665168224813/194525000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3333659073873702877072138563153965437726770199011854208099713596839357265874491727070540388026033624460298679952731084469305917049325615525450178469848328189190987515067361935441257325041637643933867682767907456216761281466540773372608413477839109 (-746898015650228893123221/194525000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3328444478211739831000464835420250939491283047418247380246766305778379757257182528489420508737840463178033514619883655223246682467461444763773162058945384964963186291564750574620010987747366318733847550764215438174488628607295479234759146327712005 (-372864851058129947823999/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3317538367574274993311936437537003704287478023731368900681607430704265937691436627826591442683000117661770803984848037648270196204187154708231904089238699418483757352632319511294584533959398564383110709737525555235376280748494785252945229965631749 (-1486572429170639968523691/389050000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335450686001637419636259281299131069224326418892655401052630548707777486206368551345166456552012235136581629161517634252530919505392955484239219523764993012428217420462708079604990490293049802201338125025069566348653329487129892369344666102149248 (-149459885047487215489359/38905000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334457099757275489944667876256522571861361946059977130220434182374849635841089284422664686974843294722393151311758932495866570862797309481262666255871764485797217764781244869706293714710173787780247918108780661438162419340395731818135801370190086 (-1494153611671796635874721/389050000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3322278883038218614085407295900602485513783918491718639561045880428708388957485439456740145711836571923859852334744136531773625971606243461679896658758150505729036155356043876220203019149562606487498650258381616238941839411950236175570733540925703 (-1860870762557680414887447/486312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3330536750068576092864131046507620986337583640613954852758719529284130508456589783000204225412486366134339627994061174915560643812280085861531071399775451487175981687059682459401974508133229882113761504391295557964440632521760310752239554819727624 (-1492396915109401759303143/389050000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323556511069262634557927924079297224212289148910828873040053864232762987067698424618047199781654222527605433651052313722717798019515975329396704505887149612335379735358597915913611447047213612420254879956394364079409709738325741850706451347005570 (-372317279108206847989101/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318253668403789144037272669073096238044080579774351533838145196403554980537447608431443100967631588249089192762073116782915069840692504716849099134151661741566996196325031479907515235769930970730578012175197995694545867282443629367292585023651970 (-371723234007062144428077/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3302116865100768898806634102913195125269383757574099087211951210204176634827772696203582675950579506082663130103687664687928883232903319989825505189682263981589099523084517247505315224925406132523797442323676575994175378306002402207928077595787394 (-295932425566375603729821/77810000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3297273724727193753428238109598956440657183443102804559401169560288144022183965283670807299108406351927684437875934398831719408349595139954220347999484431766877121882666631930506744208346299602737171643271859651716574723253599539116243601607041289 (-92343246756187086283419/24315625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3335457848907766398653635381074251609824838053835608530072121724061638876069101839185300991118869435074077122448336679236493067195824248812009110544508675384855658840733270567956815332468517658705968684060079464066906129269534175589485985235149066 (-298920416489467632336021/77810000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3333765449541452506443144372384257540927841182678985770907275138299520460976215185698521034138942637913508673845605688014324508765240476408768463926134204987953341823412664140244799111786391593019055479432508850389755389921800309554618517902270730 (-1493843696009386953146307/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3319945911488515095719946463676995648741039744188087779343113876833529896785702531425865487310129253979020304143582089115801446033026961992511398683347373745141196226692311304530308946261654283242475032512702355997400087857410743014284591223480586 (-1487651221479109436101293/389050000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3302617070370960660393378462664194725166110827804114995041015245230890073816757027713018083846298896431703458521142825962774207031565280310144924018906556192783098832990319286475683561212774032762619370575118578847065875478269076389625347196113025 (-1479886266866176760511981/389050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3333811161906021761933566831934704601747108406766582517765222273655110812658774952750544157694274926617970073264676013088926340225955857630898020878834127711691745645989239252465687423376274310173745523992495875821412916153327536944914710311112976 (-1493864181487586367831813/389050000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2953505542986642243955846000768693019292794323552486156978202902292635163276163113227680630246181030738217011203033139880175369806579809640483939005396118577538165687151489944059433627804280595688603852744681717385595259362416778389068197722984721 (-7423864209827804179337343/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2540487374573632080787744773976406133762070480445984187189320107346150281203163422459598565192919524499333590246481332300069851942801889891299913064896774735133907667772844374737251309485348645818164934275867132653459976336428235053607063599657233 (-7461761956139721857863191/1945250000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3332990501239081178386297006158634229119354955240788792943876681125839651461903514555796616008549700113182247058758189637834603371363893287384286434476265506051549929931846273041291457622633855894470606722223418444259028684212716259825102830379275 (-93343526254640008128819/24315625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335847016109491716549389522912422197748638732947519974716307618966197410785658571794553258358476787411855343389849344088538087555190974087881336970259716278818421920848856757795320486018292296305073879052224950227403906589158345987496575214960911 (-467117629556095099398411/121578125000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3257647981035618727084682853887888251660846491915263387447202886514592079610021556843688553341308169188261451611779891646841037322671175685472965825030660195438503042240821268977673064149083543066703823943834517447836292686191740858679543222706453 (-298338178153381436870097/77810000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3308043219209579777987685233459768722432179397549685014285748613929266130169734226355799930595239536794251698800425643065013649599430834550233482012982771043343836089698670686773461259159297453528546780174630142199002074245446860745093588813635862 (-7411588576561970384658069/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1566105741092549258781741458163749897179103247815422662095236016863340759767764120581782871572167768601246861457505693221832578340020117072896909136711592676444307037541189260046286378419468171541060475764571903706366969283506547711476799566454914 (-743478921870429092677629/194525000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3325254380291166444731030374566107048103610571112263620768644028272793498250533598404518210947128741622162745821378665975236688785819569028636634684628522867510528114042718400863103176220958207911556015582452300825269141607416734210546875801292928 (-7450149617236726110971727/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2801731897129686505515812460721254067693934545971653388200545367523374813724780290713342478264765629778528621629893567819572798360742675800335489896289638169518970467449934288629879561873879548703715878460125619556807106525492711680394612674826522 (-14941523609253566937344013/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3073596274547356850717221156815100239480264492500364604813245300687740370294488727570332664947363539330479163518323472021121560535302932319237098609746037267752902145482621004781703853043312866645334552673741923530643370955753811156480860952998157 (-747410384234104900384371/194525000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3307294995058802484815928507976544962074225234670811448098380955405135533760973654840811307050533521694588512809499140408737256556203674768115849491398847985769584824017293115413683662322511760990934356915053901530379625625458701850213750607638659 (-3704956075705309477761999/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2381421421432518372050190748388798968105126274235974954524075837178083733343526792861885992574006796941408325079037798215998203971749859343313233655536621355757360980425164401092910814480296103230115885269384013397080862341341058415261370340049180 (-7440851342086103411975703/1945250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2132802393501151224903189909424057582880309551221682114949152593598160568018885063010992706177847689400927207400759294654100255945512915262083675630813206069730056664608279086335862879216453677205494634486431726914159763839479572708804529077629056 (-14916848141287169623929531/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1287744842238194794575915788664830579226033450886117064106287569260211771569473757801020629426740211544560430963342944433366572823452196817292650364390353003838489994750280244443641655606280142345726166552528764208176416722725072297552520231584023 (-7432800339704804409938829/1945250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2974468295688527475999291749208216187461729551201397731903198392857376702889531095193875992599358425131581890926273804545920835288270939628272840278712404258891630611288635778284117140681375065644697916978335262093315033678390437558386282732810525 (-14836662534162452382220209/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2224938933180174760712591666667041086487550546461109570889491247612652223760630839512865115380785515341922884939437680149828466919171691922046882050295825107859285255204138605031219619655286849146098625573492789470211157474101532602923266644512898 (-481471795822666679921199/125500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2222832700168120628825625673395083040382932514774233402701260680200840235809145086763712528274768974993380799237494189530287953709119713558302957899763855785761981220798744626410810682144687313711508290036453702859354179441437439295364867743912222 (-7411071855248271976352421/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1357701117501910090957424088961535250090903545700969778537007047991664028177764679230046653440499538981580220501855473273618647260579488450204435661310789499892651751292353973553279520726812044204156760429647104346425448958185258991260452007047450 (-7393191332335431171944463/1945250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2571738144231372543092148672255628179991251590459429925326568262092968251133337947565912382092573982910035450839607199245219097829249157284150735241404789257383200641847039070652560596139372669725915086253102812569850873926437349022896974205481241 (-14933590068945515299264947/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1820936597500634218828352506459271284604887415342905438573430978009493298147301248938584661318739823643843963306418709905657051290116740361870199660707562038493106180939536755915035393965591381138718583232921225046683861267134379559126343161749634 (-3723348013344484826233803/972625000000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2807261686708259993798993591103096220315898299863619325088770834671416857911200635528001323678556064722529120096790259835388080863174069143886208989246701357684595272545282483293090755936949152100226460539007420804028125194707215974725291731788042 (-3712508614559309180208237/972625000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3331695864561847411586748387185906692459903318645779942529847375909203923689974112378298007918840412063438698540244958120825840142311942055466610209659986216172471559658688457821437460473201185303136167669419789708162215362671459159066121055682826 (-7464581706737403719032257/1945250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3066232286108045613701037275651486825239984572820494442862260263303257298686192928736648650216393434872006966541627173974304864943115671292599247481144960640472103412176632256324482605797986382025263996298041263860402662723899076892989514221826318 (-923590329465996034019979/243156250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3303434657499998413919369849975772001799160655512122783769447596404638493769267736893903868487518701009938729756102310470357691832116680960610532139350717695107813235514031943571064728842743836250458606252709301229379064956824799519789422924955920 (-7401263099585879510214249/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3102586066373724057515250378170148162273727391868304204916625854780764956059486303631807939926856243453440007993044431693001374422050904652860510013859884120719339466238040982356883421741341486479402934413675932116543025095171866247043578465710352 (-14934798526065174361842111/3890500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2424030346221797158429891790855623138707208649540115620330705803942521878944161466399604961019691526507192088628705197371297488318039277777324047227021484194723133168458414876864945482537712253643769521196125849376494134292584613074160502662226191 (-14871687732096845404477209/3890500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3288384271704772890433071077936988667018655839187656871161104457336852204885649875832539198539314682080339912300956397784866170980002254787872886128664010770716230162092733981250615443108278341921458030231338428169155872993628738985313853831692556 (-184188578000454852994161/48631250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3217086892038244034104523078475547639976829349101377435316390424722080077580751266371218304939063763519562628012738582556326173744418916202938120342833523928094376474355639257027597843955974339610807193712783898750522337337153524350006931238260866 (-14911775658331589953287321/3890500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2936097441056902863075510537695380728083971767362112590208858403920793330240267030220685256488032116112461951942514273923539084685462464340920028287624708224949455530939919454855672127032979891492766008082523873509395248737322470632619632423567628 (-14926649654687586594080061/3890500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3287076715749574888116219614627897484358399167499005810813786854931243225958775694089222984294255359418929935521148314697714005832613766026105630703169029812856715911666271198048412973481962259745318976161949015792064508834197179734632741745635606 (-740375945946965286850623/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1934802841775981508538598227101768266999966205014998711030461994724166859937795488924124137849570479280287191728587722383738254796706108372775245541327132556851151939335798392202217861951464162758993232348615707001725936649769233803373411057475714 (-3695067350726127966801387/972625000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3331521324074681128536837855283976701749106316841781052294987640587147551964566622156505153779835588139836244873316793166805557965836869631935595264486394781721468996029838444586274242677968574881361578861325264509073359500583573131015028489883917 (-14928381030680076906908727/3890500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3017503452462882915617164005851027343730602679866484117175011075379344216479704574801869123810445303705835789854718700846337555640878102284289044344338423811966322360782772662661780195715960592913465298262830952043223398314386379858126721720598818 (-742346422330466858436609/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2274511140416439443081215110625311663980854973021445297637749534275504729237814623696718316077798206166382204286841874671189272233135918872545839883103605360070225367755266204041266689322652890150180369888964516696655003085736495621921560339103874 (-3728975633949621586533777/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2356031810414347864466467568619225685211334944140038085182041173336946953227360233281499084233986577370984447977534953916097819206482536315159434776936246807480178355918891281403132506212709018702518088001780688565169930582449924830382330498408578 (-370845964380901430218929/97262500000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2855280428910183337899744068245306873599387283673395695950287791868153936331640971212347256677200092839632336842202774145497829992258763516528666531209756377793097354547041488813407520840397928173393066286550721584502812305902764097827469132767498 (-7434052001173446520292229/1945250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3305809147858319863503566924281724606551961421786472041690585482182536082139549627521080032492003108459002267366762775570802332701306991676759411417807761967588997581804545503034830295605594852591341693388004468982984695944004824084967460381712650 (-3703291639193460093008361/972625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3254533028512071714466827698729506226828374002174295315854606175438266724073534218794904242055020521170393774517115417742665079095033306220794922382110442168732554904657485863314738098732741065957273486705102288256631990434694865021315983452655745 (-14821893191983581329458707/3890500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2905922696181337196230067757737829131837270300162942481566549507181572597418596491978397567643291526916336684535016004347686104185322542047796846850748442466559927955194981266517536349815870015400173179570961920128024617820301918925585652224397584 (-7470787874029709220623943/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2978978009293527640021900466072433895143387450179426710718607621772472975036782639111923234599489345489918239322238800373569066269526010148505260778588335622392645466562988295053923515703692867005975558495377033322907227403763308078254471358251280 (-7396754777249273794034169/1945250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2384565181862170417869761446955803848722584199879023043717468746419077342905482045287296969718710098791641920198235905999604153371119701947425646873413877824389844940360387470347834641432140621877351331157578353282534688545564916391142886301131019 (-596880037364238621314349/155620000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3150740877745168628393620494291280577718536499500286677532878664062414791201267268548009502650764417680916356254455700931545017537482177576685510060482819624855566944922628272318487140993861496763765131510331973193037468238541970647118842262847616 (-7409915134462166195569221/1945250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2564125668066710877097591075592535340851591770978729808530479949173337483505902295453144070562864573068968925314039024058814734216836954854774714787181114089348894947674044365463253743906364392452127843149055633481295806416318721429288430338789504 (-74661502345075244368221/19452500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2336939644136336082266363286521793995193031440012897201869345440028793692649174805702090478966197380257555660776579452712615734133771232740549979705204866472879009570203142648034250639898413100358242222435057375355466435874394679017075390569410689 (-1492517530392231907582557/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2269337125873564191698499636519767418872992049467088454472893950162665831673599645022540071479783513966396320578584500881385408362175118135871980300066533184114179625822418582294631053184935434355237109409981688171320201749921431645821925642686594 (-1836860264962001765433723/486312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2525488249139359179342195789272999513068594708223300137578955512304546518016533436939325741790586344670839225577380429754816606601007291495872467178340338744706089692381997052903445554880895589578662231598953685980076932727348213416357749558698253 (-14919496035665531499761361/3890500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3327371605108262069542311317608015034082864203542031685976215542455221911980521652193258568986806743211998581101652356808179778242044486858112118332692970077763766580179481735568389927921377103178331282472794534074197407858235073088825982847316234 (-2981957346547113285841581/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2795634909573415814903842260176532182822048769107635968470736383414530853139329233379240690789548155110142410013172997596082789212954849539640761219289429913221757935622378873508450000389999938614321153750169578981683502497639967150127132732051586 (-2949759225539217022399347/778100000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3294451096914506610380459360708490739977928420586945144104272667868584866223728274542529449613496084618856141510903968065551585285102176439326965209523006663907336153878454995814160721607180617417234701957819476044549585844964815670618547249148033 (-1476227116986717949646961/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2839980383277695025037176760555931502873922870797795338135141579755988179794800055766612478604395389778502507093836969610720698992608572001647376080418730417919649562318430843224904415835130063197306999401818993964033782547164399266256574218952991 (-2985938168835744482688933/778100000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3296744164565339107942467946528461107674102091091044107104700612787011966509868528353103361844748786280905211311521807047624943786364308509945710756401547596889559634547012629450633105204359763859850483777064616002595817101646066206418362487238786 (-3693136561699299631186659/972625000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2856129767248571069527450620266036990289794163207248840140480126028279507879577916299574388646254046477092478556369164236401740969433616112543140601659003909475965205149544151273687726258508374210904160558677987941939032660787025427080832992305282 (-2988954712982028321786213/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1446548554874190360670448238664944901669750418183211973954304354623284722891853165801721036727265734916266464128521280543303890684424678149688039416719164798699352376308319393089630538713202552190214664350489185233043518658349715301428875629768834 (-14698746067316472764112219/3890500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1811516360110583710113664091531832878142515401868584007135472305224521867389442229071414238906597580938180573518134871950415869831256054827864134588216833388931664693061288169712423428451379691051182712785658690409230806959154483408964158752694402 (-14899128517560234789392823/3890500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2123582092356360972538422164524643267049059988820803636040118821179801010861400651840419249518564202897610218163418983740880618557430344341482332752953595720314881443488053568284648868245686323924037140641103491962938296187394009220690123111485733 (-7464834801848111732059977/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1590395937184168049013800059228539390999043839891784701674343200774565880148329127007863510271329266026613046165475489508609853606519993622728068767028315701326592693378817593459371761148189163312625691040120129192512966664137719935377977896644737 (-14946691293587420520324807/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2074316431455489402312982883674965967111406603806978060740203858504298566552737099521773133761286524872549225367253289927737488685799706623025726770983393159325891972940309103707380045425544473745390076640525982528227887841162755088068775827800194 (-3734784231475306570387353/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2138229141419191756986158704754382650270155515897396030373942986893053911965331416667576987247120934757588111134062646587340815480836815233764132468872724756006542092397744817040531691512221471769831616896452101117164670247255009904838682778411138 (-14934445568182352048058957/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1193232848464388804711758731898911915905600956679471538479734952158399433920333598572930945390734680828501884453447961549631489717589501126063683736643220695438078736566793602945844339378450114530840978689047683692199651655065627981163038817132674 (-366424124104729289860179/97262500000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2630494473424742951737892166197156802016253912533994458283584169997492175713541323068256920847538068200291130547079823791790053059570517369612343399591712499017584039340705530922226706128378031380031841505555919392749994300366533114750431987478815 (-14702068940304095752687257/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2260836996334456301098653350377639836138960234136681258904341653550294988248118445294228963612852254599386911681097175008466129967717433823975976162656093953872051001335069426041831066403078226360642208587851809532573009897364011770338779529187458 (-7385018117754786286789371/1945250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2406847940952452386048618431061542175909396529347148574336168402381301992080596493709416658190104915373995836407483081338957450730574890628467165071876004990452407808074534625666042699501996825244923362615556230887784551580876319308945819056730399 (-7368239427890622531272253/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2523093364033768550465411355665271248421187744081452105413027814890771080242727868937305303482612147883107095676064592563239757008015728842783140897598722647858517623754009306548185599903575801898886092566190344799812383773648151800632267926179970 (-14720084414826180734071053/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3075274217866756465770653158916953871830667416496756360327045657954263004136715840614383241763944847202852207125278022361556176867045229516864744173983062155550269907784220256941864724440324890927020429342414459925191321487910254006225960090194050 (-7008273285240562620563799/1945250000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (251/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤618) (j : Fin n) :
    Fin 618 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem supportThrough618 : ∀ j : Fin 42,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP503D160N64 (503/343:ℚ) := by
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
  by_cases h576 : j.val<576
  · let offset : Fin 64 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough576 offset
    rwa [atIndex] at valid
  by_cases h618 : j.val<618
  · let offset : Fin 42 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough618 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 618 40 7 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3335348425749046083821781967899847418595121702009786435821650924949724708520511120930861290350629539059851623537645114488501533410940760256207765459910552625622706432069957265814205217372714236763283616864986411403682584644868222877958402673156352 (-747276515310513286222491/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334256069540896870763194122949903735987273619806258283521582438221372887451184355963618190256925519344316583829808964823604853660526321526341169302826702436815526646208866592971865091592518649395013720602003153428965738020480860605297593805644032 (-29881271168886766248111/7781000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3336077791921504571815268782070661303467118850720772599943992257528579749576031346559005068658966703315674642015515305685132653402527427667297455467906025376058573875011860979200040613811463947884859188136324848188944288775042022019413503203287296 (-373719964514030420224551/97262500000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 618 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3336056485531636938747287334883844739142840820731742088729816268166342437756252399293260841343819270306390432219160675622484062709282726039566513582789356589308149353984679724065376280179674844355472570158345797836427750735283900786903200534290560 (-373717571751127621780647/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335380645803161094429132114160960809668160062986954804936878642426917509713940575692990257514650839296485662843689395261342134971123616291919411661686627886018440593682638912050249649058012360944723251022887396863830335518092023312203888601829504 (-298913489526685603281741/77810000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 618 40 7 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 3327900435956038887812798387859496375620791430322478510587696789593687760351675355754756655645306850052922802688467189749541154853710794233585745782952255213670098941532095066856447289336820543983801993333217568531613290938261660507975665911275779 (-1491215630487058561773351/389050000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 618 40 7 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 3327330737472929420240792467162870113569893504847936329772247026476191613380750555649107649626761328912409869123923110724896263096364586988979644978029150473702927422962722150813346925066870884433725637688298764499636836836195054621301335037124738 (-745480165710374281356387/194525000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 618 40 7 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 618 40 7 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3334299020930740400323517875069174021675963943872727607698150856260026036541263594271645851154878556006415945410211069411276385877214097235732721967212563352927850127234737092889313541627940396412814361888238575578178399519494639960150376166293634 (-1494082796496383258477283/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334103642898470689476174731730554852973141936160197073987581359390017744493695645362199720649900701538489887108069514844217981248223102499325961932227012428518276058347850222540009614587319859996171279768680049190783420043774695116516603281514626 (-298799051301846307156953/77810000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3319592897427543174521898959749906550158825340499762294899051626946396245328250788232640259152045334627167436238731460362169204455966383112952240315959272090874990891051207880704583228550160870784032918914641164818169121569813714676734296602267778 (-1487493048535948275200601/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3321417511017533715518057870253483237724808200653424485835064650472739985508584880271154932443462490832812252946490691618364989674842216606534593066019453052317865910354985702304378495940889604070696429800991058395605499193465441319171192461926660 (-744155325944665168224813/194525000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 618 40 7 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 3333659073873702877072138563153965437726770199011854208099713596839357265874491727070540388026033624460298679952731084469305917049325615525450178469848328189190987515067361935441257325041637643933867682767907456216761281466540773372608413477839109 (-746898015650228893123221/194525000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 618 40 7 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 618 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3328444478211739831000464835420250939491283047418247380246766305778379757257182528489420508737840463178033514619883655223246682467461444763773162058945384964963186291564750574620010987747366318733847550764215438174488628607295479234759146327712005 (-372864851058129947823999/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3317538367574274993311936437537003704287478023731368900681607430704265937691436627826591442683000117661770803984848037648270196204187154708231904089238699418483757352632319511294584533959398564383110709737525555235376280748494785252945229965631749 (-1486572429170639968523691/389050000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 618 40 7 :=
  .split 1 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 618 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3335450686001637419636259281299131069224326418892655401052630548707777486206368551345166456552012235136581629161517634252530919505392955484239219523764993012428217420462708079604990490293049802201338125025069566348653329487129892369344666102149248 (-149459885047487215489359/38905000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334457099757275489944667876256522571861361946059977130220434182374849635841089284422664686974843294722393151311758932495866570862797309481262666255871764485797217764781244869706293714710173787780247918108780661438162419340395731818135801370190086 (-1494153611671796635874721/389050000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 618 40 7 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 3322278883038218614085407295900602485513783918491718639561045880428708388957485439456740145711836571923859852334744136531773625971606243461679896658758150505729036155356043876220203019149562606487498650258381616238941839411950236175570733540925703 (-1860870762557680414887447/486312500000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 618 40 7 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 3330536750068576092864131046507620986337583640613954852758719529284130508456589783000204225412486366134339627994061174915560643812280085861531071399775451487175981687059682459401974508133229882113761504391295557964440632521760310752239554819727624 (-1492396915109401759303143/389050000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 618 40 7 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 618 40 7 :=
  .split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323556511069262634557927924079297224212289148910828873040053864232762987067698424618047199781654222527605433651052313722717798019515975329396704505887149612335379735358597915913611447047213612420254879956394364079409709738325741850706451347005570 (-372317279108206847989101/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318253668403789144037272669073096238044080579774351533838145196403554980537447608431443100967631588249089192762073116782915069840692504716849099134151661741566996196325031479907515235769930970730578012175197995694545867282443629367292585023651970 (-371723234007062144428077/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3302116865100768898806634102913195125269383757574099087211951210204176634827772696203582675950579506082663130103687664687928883232903319989825505189682263981589099523084517247505315224925406132523797442323676575994175378306002402207928077595787394 (-295932425566375603729821/77810000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3297273724727193753428238109598956440657183443102804559401169560288144022183965283670807299108406351927684437875934398831719408349595139954220347999484431766877121882666631930506744208346299602737171643271859651716574723253599539116243601607041289 (-92343246756187086283419/24315625000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 618 40 7 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 3335457848907766398653635381074251609824838053835608530072121724061638876069101839185300991118869435074077122448336679236493067195824248812009110544508675384855658840733270567956815332468517658705968684060079464066906129269534175589485985235149066 (-298920416489467632336021/77810000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 618 40 7 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 618 40 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3333765449541452506443144372384257540927841182678985770907275138299520460976215185698521034138942637913508673845605688014324508765240476408768463926134204987953341823412664140244799111786391593019055479432508850389755389921800309554618517902270730 (-1493843696009386953146307/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3319945911488515095719946463676995648741039744188087779343113876833529896785702531425865487310129253979020304143582089115801446033026961992511398683347373745141196226692311304530308946261654283242475032512702355997400087857410743014284591223480586 (-1487651221479109436101293/389050000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 618 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3302617070370960660393378462664194725166110827804114995041015245230890073816757027713018083846298896431703458521142825962774207031565280310144924018906556192783098832990319286475683561212774032762619370575118578847065875478269076389625347196113025 (-1479886266866176760511981/389050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3333811161906021761933566831934704601747108406766582517765222273655110812658774952750544157694274926617970073264676013088926340225955857630898020878834127711691745645989239252465687423376274310173745523992495875821412916153327536944914710311112976 (-1493864181487586367831813/389050000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2953505542986642243955846000768693019292794323552486156978202902292635163276163113227680630246181030738217011203033139880175369806579809640483939005396118577538165687151489944059433627804280595688603852744681717385595259362416778389068197722984721 (-7423864209827804179337343/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2540487374573632080787744773976406133762070480445984187189320107346150281203163422459598565192919524499333590246481332300069851942801889891299913064896774735133907667772844374737251309485348645818164934275867132653459976336428235053607063599657233 (-7461761956139721857863191/1945250000000000000000000:ℚ) true))))

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 618 40 7 :=
  .split 2 false packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 618 40 7 :=
  .split 1 false packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 618 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3332990501239081178386297006158634229119354955240788792943876681125839651461903514555796616008549700113182247058758189637834603371363893287384286434476265506051549929931846273041291457622633855894470606722223418444259028684212716259825102830379275 (-93343526254640008128819/24315625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335847016109491716549389522912422197748638732947519974716307618966197410785658571794553258358476787411855343389849344088538087555190974087881336970259716278818421920848856757795320486018292296305073879052224950227403906589158345987496575214960911 (-467117629556095099398411/121578125000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 618 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3257647981035618727084682853887888251660846491915263387447202886514592079610021556843688553341308169188261451611779891646841037322671175685472965825030660195438503042240821268977673064149083543066703823943834517447836292686191740858679543222706453 (-298338178153381436870097/77810000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3308043219209579777987685233459768722432179397549685014285748613929266130169734226355799930595239536794251698800425643065013649599430834550233482012982771043343836089698670686773461259159297453528546780174630142199002074245446860745093588813635862 (-7411588576561970384658069/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1566105741092549258781741458163749897179103247815422662095236016863340759767764120581782871572167768601246861457505693221832578340020117072896909136711592676444307037541189260046286378419468171541060475764571903706366969283506547711476799566454914 (-743478921870429092677629/194525000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 618 40 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3325254380291166444731030374566107048103610571112263620768644028272793498250533598404518210947128741622162745821378665975236688785819569028636634684628522867510528114042718400863103176220958207911556015582452300825269141607416734210546875801292928 (-7450149617236726110971727/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2801731897129686505515812460721254067693934545971653388200545367523374813724780290713342478264765629778528621629893567819572798360742675800335489896289638169518970467449934288629879561873879548703715878460125619556807106525492711680394612674826522 (-14941523609253566937344013/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3073596274547356850717221156815100239480264492500364604813245300687740370294488727570332664947363539330479163518323472021121560535302932319237098609746037267752902145482621004781703853043312866645334552673741923530643370955753811156480860952998157 (-747410384234104900384371/194525000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 618 40 7 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 618 40 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3307294995058802484815928507976544962074225234670811448098380955405135533760973654840811307050533521694588512809499140408737256556203674768115849491398847985769584824017293115413683662322511760990934356915053901530379625625458701850213750607638659 (-3704956075705309477761999/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2381421421432518372050190748388798968105126274235974954524075837178083733343526792861885992574006796941408325079037798215998203971749859343313233655536621355757360980425164401092910814480296103230115885269384013397080862341341058415261370340049180 (-7440851342086103411975703/1945250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2132802393501151224903189909424057582880309551221682114949152593598160568018885063010992706177847689400927207400759294654100255945512915262083675630813206069730056664608279086335862879216453677205494634486431726914159763839479572708804529077629056 (-14916848141287169623929531/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1287744842238194794575915788664830579226033450886117064106287569260211771569473757801020629426740211544560430963342944433366572823452196817292650364390353003838489994750280244443641655606280142345726166552528764208176416722725072297552520231584023 (-7432800339704804409938829/1945250000000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 618 40 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2974468295688527475999291749208216187461729551201397731903198392857376702889531095193875992599358425131581890926273804545920835288270939628272840278712404258891630611288635778284117140681375065644697916978335262093315033678390437558386282732810525 (-14836662534162452382220209/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2224938933180174760712591666667041086487550546461109570889491247612652223760630839512865115380785515341922884939437680149828466919171691922046882050295825107859285255204138605031219619655286849146098625573492789470211157474101532602923266644512898 (-481471795822666679921199/125500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2222832700168120628825625673395083040382932514774233402701260680200840235809145086763712528274768974993380799237494189530287953709119713558302957899763855785761981220798744626410810682144687313711508290036453702859354179441437439295364867743912222 (-7411071855248271976352421/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1357701117501910090957424088961535250090903545700969778537007047991664028177764679230046653440499538981580220501855473273618647260579488450204435661310789499892651751292353973553279520726812044204156760429647104346425448958185258991260452007047450 (-7393191332335431171944463/1945250000000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 618 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2571738144231372543092148672255628179991251590459429925326568262092968251133337947565912382092573982910035450839607199245219097829249157284150735241404789257383200641847039070652560596139372669725915086253102812569850873926437349022896974205481241 (-14933590068945515299264947/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1820936597500634218828352506459271284604887415342905438573430978009493298147301248938584661318739823643843963306418709905657051290116740361870199660707562038493106180939536755915035393965591381138718583232921225046683861267134379559126343161749634 (-3723348013344484826233803/972625000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 618 40 7 :=
  .split 1 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 618 40 7 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 618 40 7 :=
  .split 2 false packedTree30 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 618 40 7 :=
  .split 1 false packedTree27 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 618 40 7 :=
  .split 0 false packedTree26 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 2807261686708259993798993591103096220315898299863619325088770834671416857911200635528001323678556064722529120096790259835388080863174069143886208989246701357684595272545282483293090755936949152100226460539007420804028125194707215974725291731788042 (-3712508614559309180208237/972625000000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 618 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3331695864561847411586748387185906692459903318645779942529847375909203923689974112378298007918840412063438698540244958120825840142311942055466610209659986216172471559658688457821437460473201185303136167669419789708162215362671459159066121055682826 (-7464581706737403719032257/1945250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3066232286108045613701037275651486825239984572820494442862260263303257298686192928736648650216393434872006966541627173974304864943115671292599247481144960640472103412176632256324482605797986382025263996298041263860402662723899076892989514221826318 (-923590329465996034019979/243156250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3303434657499998413919369849975772001799160655512122783769447596404638493769267736893903868487518701009938729756102310470357691832116680960610532139350717695107813235514031943571064728842743836250458606252709301229379064956824799519789422924955920 (-7401263099585879510214249/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3102586066373724057515250378170148162273727391868304204916625854780764956059486303631807939926856243453440007993044431693001374422050904652860510013859884120719339466238040982356883421741341486479402934413675932116543025095171866247043578465710352 (-14934798526065174361842111/3890500000000000000000000:ℚ) true))))

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 618 40 7 :=
  .split 1 false packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 2424030346221797158429891790855623138707208649540115620330705803942521878944161466399604961019691526507192088628705197371297488318039277777324047227021484194723133168458414876864945482537712253643769521196125849376494134292584613074160502662226191 (-14871687732096845404477209/3890500000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 618 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3288384271704772890433071077936988667018655839187656871161104457336852204885649875832539198539314682080339912300956397784866170980002254787872886128664010770716230162092733981250615443108278341921458030231338428169155872993628738985313853831692556 (-184188578000454852994161/48631250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3217086892038244034104523078475547639976829349101377435316390424722080077580751266371218304939063763519562628012738582556326173744418916202938120342833523928094376474355639257027597843955974339610807193712783898750522337337153524350006931238260866 (-14911775658331589953287321/3890500000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 618 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2936097441056902863075510537695380728083971767362112590208858403920793330240267030220685256488032116112461951942514273923539084685462464340920028287624708224949455530939919454855672127032979891492766008082523873509395248737322470632619632423567628 (-14926649654687586594080061/3890500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3287076715749574888116219614627897484358399167499005810813786854931243225958775694089222984294255359418929935521148314697714005832613766026105630703169029812856715911666271198048412973481962259745318976161949015792064508834197179734632741745635606 (-740375945946965286850623/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1934802841775981508538598227101768266999966205014998711030461994724166859937795488924124137849570479280287191728587722383738254796706108372775245541327132556851151939335798392202217861951464162758993232348615707001725936649769233803373411057475714 (-3695067350726127966801387/972625000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 618 40 7 :=
  .split 2 false packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 618 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3331521324074681128536837855283976701749106316841781052294987640587147551964566622156505153779835588139836244873316793166805557965836869631935595264486394781721468996029838444586274242677968574881361578861325264509073359500583573131015028489883917 (-14928381030680076906908727/3890500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3017503452462882915617164005851027343730602679866484117175011075379344216479704574801869123810445303705835789854718700846337555640878102284289044344338423811966322360782772662661780195715960592913465298262830952043223398314386379858126721720598818 (-742346422330466858436609/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2274511140416439443081215110625311663980854973021445297637749534275504729237814623696718316077798206166382204286841874671189272233135918872545839883103605360070225367755266204041266689322652890150180369888964516696655003085736495621921560339103874 (-3728975633949621586533777/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2356031810414347864466467568619225685211334944140038085182041173336946953227360233281499084233986577370984447977534953916097819206482536315159434776936246807480178355918891281403132506212709018702518088001780688565169930582449924830382330498408578 (-370845964380901430218929/97262500000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 618 40 7 :=
  .split 0 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 618 40 7 :=
  .split 1 false packedTree42 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 618 40 7 :=
  .split 0 false packedTree41 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 618 40 7 :=
  .split 2 true packedTree38 packedTree49

private theorem packedTree50OK : packedTree50.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 2855280428910183337899744068245306873599387283673395695950287791868153936331640971212347256677200092839632336842202774145497829992258763516528666531209756377793097354547041488813407520840397928173393066286550721584502812305902764097827469132767498 (-7434052001173446520292229/1945250000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 618 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3305809147858319863503566924281724606551961421786472041690585482182536082139549627521080032492003108459002267366762775570802332701306991676759411417807761967588997581804545503034830295605594852591341693388004468982984695944004824084967460381712650 (-3703291639193460093008361/972625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3254533028512071714466827698729506226828374002174295315854606175438266724073534218794904242055020521170393774517115417742665079095033306220794922382110442168732554904657485863314738098732741065957273486705102288256631990434694865021315983452655745 (-14821893191983581329458707/3890500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2905922696181337196230067757737829131837270300162942481566549507181572597418596491978397567643291526916336684535016004347686104185322542047796846850748442466559927955194981266517536349815870015400173179570961920128024617820301918925585652224397584 (-7470787874029709220623943/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2978978009293527640021900466072433895143387450179426710718607621772472975036782639111923234599489345489918239322238800373569066269526010148505260778588335622392645466562988295053923515703692867005975558495377033322907227403763308078254471358251280 (-7396754777249273794034169/1945250000000000000000000:ℚ) true))))

private theorem packedTree52OK : packedTree52.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 618 40 7 :=
  .split 2 false packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 2384565181862170417869761446955803848722584199879023043717468746419077342905482045287296969718710098791641920198235905999604153371119701947425646873413877824389844940360387470347834641432140621877351331157578353282534688545564916391142886301131019 (-596880037364238621314349/155620000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 3150740877745168628393620494291280577718536499500286677532878664062414791201267268548009502650764417680916356254455700931545017537482177576685510060482819624855566944922628272318487140993861496763765131510331973193037468238541970647118842262847616 (-7409915134462166195569221/1945250000000000000000000:ℚ) true)

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 618 40 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2564125668066710877097591075592535340851591770978729808530479949173337483505902295453144070562864573068968925314039024058814734216836954854774714787181114089348894947674044365463253743906364392452127843149055633481295806416318721429288430338789504 (-74661502345075244368221/19452500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2336939644136336082266363286521793995193031440012897201869345440028793692649174805702090478966197380257555660776579452712615734133771232740549979705204866472879009570203142648034250639898413100358242222435057375355466435874394679017075390569410689 (-1492517530392231907582557/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2269337125873564191698499636519767418872992049467088454472893950162665831673599645022540071479783513966396320578584500881385408362175118135871980300066533184114179625822418582294631053184935434355237109409981688171320201749921431645821925642686594 (-1836860264962001765433723/486312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2525488249139359179342195789272999513068594708223300137578955512304546518016533436939325741790586344670839225577380429754816606601007291495872467178340338744706089692381997052903445554880895589578662231598953685980076932727348213416357749558698253 (-14919496035665531499761361/3890500000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 618 40 7 :=
  .split 1 false packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 618 40 7 :=
  .split 2 false packedTree54 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 618 40 7 :=
  .split 0 false packedTree53 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 618 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3327371605108262069542311317608015034082864203542031685976215542455221911980521652193258568986806743211998581101652356808179778242044486858112118332692970077763766580179481735568389927921377103178331282472794534074197407858235073088825982847316234 (-2981957346547113285841581/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2795634909573415814903842260176532182822048769107635968470736383414530853139329233379240690789548155110142410013172997596082789212954849539640761219289429913221757935622378873508450000389999938614321153750169578981683502497639967150127132732051586 (-2949759225539217022399347/778100000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 618 40 7 :=
  .split 2 true packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 618 40 7 :=
  .split 1 true packedTree50 packedTree61

private theorem packedTree62OK : packedTree62.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 618 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3294451096914506610380459360708490739977928420586945144104272667868584866223728274542529449613496084618856141510903968065551585285102176439326965209523006663907336153878454995814160721607180617417234701957819476044549585844964815670618547249148033 (-1476227116986717949646961/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2839980383277695025037176760555931502873922870797795338135141579755988179794800055766612478604395389778502507093836969610720698992608572001647376080418730417919649562318430843224904415835130063197306999401818993964033782547164399266256574218952991 (-2985938168835744482688933/778100000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 618 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3296744164565339107942467946528461107674102091091044107104700612787011966509868528353103361844748786280905211311521807047624943786364308509945710756401547596889559634547012629450633105204359763859850483777064616002595817101646066206418362487238786 (-3693136561699299631186659/972625000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2856129767248571069527450620266036990289794163207248840140480126028279507879577916299574388646254046477092478556369164236401740969433616112543140601659003909475965205149544151273687726258508374210904160558677987941939032660787025427080832992305282 (-2988954712982028321786213/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1446548554874190360670448238664944901669750418183211973954304354623284722891853165801721036727265734916266464128521280543303890684424678149688039416719164798699352376308319393089630538713202552190214664350489185233043518658349715301428875629768834 (-14698746067316472764112219/3890500000000000000000000:ℚ) true)))

private theorem packedTree64OK : packedTree64.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 1811516360110583710113664091531832878142515401868584007135472305224521867389442229071414238906597580938180573518134871950415869831256054827864134588216833388931664693061288169712423428451379691051182712785658690409230806959154483408964158752694402 (-14899128517560234789392823/3890500000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 618 40 7 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2123582092356360972538422164524643267049059988820803636040118821179801010861400651840419249518564202897610218163418983740880618557430344341482332752953595720314881443488053568284648868245686323924037140641103491962938296187394009220690123111485733 (-7464834801848111732059977/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1590395937184168049013800059228539390999043839891784701674343200774565880148329127007863510271329266026613046165475489508609853606519993622728068767028315701326592693378817593459371761148189163312625691040120129192512966664137719935377977896644737 (-14946691293587420520324807/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2074316431455489402312982883674965967111406603806978060740203858504298566552737099521773133761286524872549225367253289927737488685799706623025726770983393159325891972940309103707380045425544473745390076640525982528227887841162755088068775827800194 (-3734784231475306570387353/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2138229141419191756986158704754382650270155515897396030373942986893053911965331416667576987247120934757588111134062646587340815480836815233764132468872724756006542092397744817040531691512221471769831616896452101117164670247255009904838682778411138 (-14934445568182352048058957/3890500000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 618 40 7 :=
  .leaf (decodeClippedLeaf 16 1193232848464388804711758731898911915905600956679471538479734952158399433920333598572930945390734680828501884453447961549631489717589501126063683736643220695438078736566793602945844339378450114530840978689047683692199651655065627981163038817132674 (-366424124104729289860179/97262500000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 618 40 7 :=
  .split 0 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 618 40 7 :=
  .split 0 false packedTree65 packedTree68

private theorem packedTree69OK : packedTree69.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 618 40 7 :=
  .split 2 false packedTree64 packedTree69

private theorem packedTree70OK : packedTree70.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 618 40 7 :=
  .split 1 false packedTree63 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 618 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2630494473424742951737892166197156802016253912533994458283584169997492175713541323068256920847538068200291130547079823791790053059570517369612343399591712499017584039340705530922226706128378031380031841505555919392749994300366533114750431987478815 (-14702068940304095752687257/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2260836996334456301098653350377639836138960234136681258904341653550294988248118445294228963612852254599386911681097175008466129967717433823975976162656093953872051001335069426041831066403078226360642208587851809532573009897364011770338779529187458 (-7385018117754786286789371/1945250000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 618 40 7 :=
  .split 2 true packedTree71 packedTree72

private theorem packedTree73OK : packedTree73.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 618 40 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2406847940952452386048618431061542175909396529347148574336168402381301992080596493709416658190104915373995836407483081338957450730574890628467165071876004990452407808074534625666042699501996825244923362615556230887784551580876319308945819056730399 (-7368239427890622531272253/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2523093364033768550465411355665271248421187744081452105413027814890771080242727868937305303482612147883107095676064592563239757008015728842783140897598722647858517623754009306548185599903575801898886092566190344799812383773648151800632267926179970 (-14720084414826180734071053/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3075274217866756465770653158916953871830667416496756360327045657954263004136715840614383241763944847202852207125278022361556176867045229516864744173983062155550269907784220256941864724440324890927020429342414459925191321487910254006225960090194050 (-7008273285240562620563799/1945250000000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 618 40 7 :=
  .split 1 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 618 40 7 :=
  .split 0 true packedTree62 packedTree75

private theorem packedTree76OK : packedTree76.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree75OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree76 from rfl]
  exact packedTree76OK

private theorem numeric310Clipped331B2S6Grouped4Support16 (p : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(251/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (251/80:ℚ) (503/160:ℚ) (503/343:ℚ) supportGrid310SharedP503D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP503D160N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![1,0,2]
  invFun := ![1,0,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B2S6Grouped4Support16 (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ))
    (hk : (887355589/778100000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(251/80:ℚ), (503/160:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((887355589/778100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((9237751389/3890500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient21 (887355589/778100000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (209817/1000000 : ℝ) t a b) :
      (receiver310Rule a b 0 2 1).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 2 1).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 2 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 1 2= -(-((1:ℝ)*P 1 2)) by ring)
      (show (1:ℝ)*P 0 2=(1:ℝ)*P 0 2 from rfl)
      (show (1:ℝ)*P 2 2=(1:ℝ)*P 2 2 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B2S6Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-726983/10000000:ℚ),(-534021/625000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-726983/10000000:ℚ),(-534021/625000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (534021/625000:ℚ) (726983/10000000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell21Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-793423/5000000:ℚ),(-7562997/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-793423/5000000:ℚ),(-7562997/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (7562997/10000000:ℚ) (793423/5000000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell21Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-801161/2500000:ℚ),(-1545621/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-801161/2500000:ℚ),(-1545621/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1545621/2500000:ℚ) (801161/2500000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell21Anchor2 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun k => (1:ℚ)*coordForm 2 2 k)-(fun k => (1:ℚ)*coordForm 0 2 k)) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receiver310Order_sound (σ := (1:ℝ)) P 0 2 2 hOrder 1 (by norm_num)


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ : ChartParameters := ⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩

private theorem physical310Clipped331B2S6Grouped4Support16Ordered (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ))
    (hk : (887355589/778100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((887355589/778100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((9237751389/3890500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(12472278944403/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)=(12472278944403/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(887054976683/625000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)+(((68824027301/400000000000:ℚ):ℚ):ℝ)=(887054976683/625000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (251/80 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12472278944403/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(251/80:ℚ)) ⟨12472278944403, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(887054976683/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(251/80:ℚ)) ⟨887054976683, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B2S6Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(503/160 : ℝ))
    (hk : (887355589/778100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((887355589/778100000:ℚ):ℝ) ((9237751389/3890500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B2S6Grouped4Support16Ordered

#print axioms solution
