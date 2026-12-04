-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split327B0S4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T20:35:49.198655+00:00
-- url     : https://prove2.me/submissions/6bcb55df-fe58-4c0b-8021-2ee0190a3c72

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

































private theorem receiver310Coefficient4 (K : ℝ) (hk : (74512619/65100000 : ℝ)≤K) :
    (0:ℝ)≤(26767/125000 : ℝ) ∧ (26767/125000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (26767/125000 : ℝ)≤(2*(74512619/65100000 : ℝ)-2)/(2*(74512619/65100000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell4Anchor0 (p : ℝ) (hp : (⟨(63/20:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (26767/125000 : ℝ) (3/4 : ℝ) (2133991/2500000 : ℝ) (1154/15625 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (26767/125000 : ℝ)
  have h2 : (⟨(26767/125000:ℚ), (26767/125000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26767/125000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(43/20:ℚ), (87/40:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(40/87:ℚ), (20/43:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(127/87:ℚ), (63/43:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(1337205815131/2500000000000:ℚ), (5387430942353/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5348823260524,5387430942353)) (right:=powerIntervalFromScaled (3/4:ℚ) (5348823260524,5387430942353)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(229075123543/2000000000000:ℚ), (72102682017/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(2229075123543/2000000000000:ℚ), (697102682017/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(5857569549251/5000000000000:ℚ), (11734674087437/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2229075123543/2000000000000:ℚ) (11715139098502,11721932752782)) (right:=powerIntervalFromScaled (697102682017/625000000000:ℚ) (11727826557747,11734674087437)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(8521753502047/10000000000000:ℚ), (8535963522003/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(4011617445393/10000000000000:ℚ), (808114641353/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4011617445393,4040573206765)) (right:=powerIntervalFromScaled (3/4:ℚ) (4011617445393,4040573206765)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(429515856643/5000000000000:ℚ), (216308046051/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(366022825553/5000000000000:ℚ), (738559036243/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8535963522003/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(738559036243/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell4Anchor1 (p : ℝ) (hp : (⟨(63/20:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (26767/125000 : ℝ) (1 : ℝ) (3766683/5000000 : ℝ) (322633/2000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (26767/125000 : ℝ)
  have h2 : (⟨(26767/125000:ℚ), (26767/125000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26767/125000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(43/20:ℚ), (87/40:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(40/87:ℚ), (20/43:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(127/87:ℚ), (63/43:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2141359999999/10000000000000:ℚ), (2141360000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12141359999999/10000000000000:ℚ), (12141360000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(82964243361/62500000000:ℚ), (6644027949801/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12141359999999/10000000000000:ℚ) (13274278937760,13288055899598)) (right:=powerIntervalFromScaled (12141360000001/10000000000000:ℚ) (13274278937763,13288055899602)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(7525555337481/10000000000000:ℚ), (7533365877641/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2141359999999/10000000000000:ℚ), (2141360000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(805746158873/5000000000000:ℚ), (201645604447/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(7533365877641/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(201645604447/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell4Anchor2 (p : ℝ) (hp : (⟨(63/20:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (26767/125000 : ℝ) (4/3 : ℝ) (1227049/2000000 : ℝ) (3274931/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (26767/125000 : ℝ)
  have h2 : (⟨(26767/125000:ℚ), (26767/125000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (26767/125000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(43/20:ℚ), (87/40:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(40/87:ℚ), (20/43:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(127/87:ℚ), (63/43:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(4640430711319/2500000000000:ℚ), (467392523221/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18561722845276,18695700928840)) (right:=powerIntervalFromScaled (4/3:ℚ) (18561722845276,18695700928840)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(993683270799/2500000000000:ℚ), (4003422614099/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(3493683270799/2500000000000:ℚ), (14003422614099/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(8149634536653/5000000000000:ℚ), (16377593998419/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3493683270799/2500000000000:ℚ) (16299269073306,16328457477887)) (right:=powerIntervalFromScaled (14003422614099/10000000000000:ℚ) (16348138513253,16377593998419)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(6105902979989/10000000000000:ℚ), (6135244442573/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24748963793701/10000000000000:ℚ), (24927601238453/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24748963793701,24927601238453)) (right:=powerIntervalFromScaled (4/3:ℚ) (24748963793701,24927601238453)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(5299644110927/10000000000000:ℚ), (2668948409399/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(3235911276979/10000000000000:ℚ), (409366272407/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6135244442573/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(409366272407/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def supportWords : Array ℕ := #[274377978366511901381401513924989304452873806821873388966601652627315482776402777910066045950524277375731629080190512706518020380947987667689935971115074722133277504160566788969419632019589607324824794874002992940910433337576292793237972571430411972500145237258066025256947613033798485214665771321596243309101022740399044795984868360992861739568442218319983132918273506102446924463236304625545768341319570151951683,
  289869034054466322836868370289058148748882591997362669658382952534269988611208065230115034322308345987314157456653484795972689218372756720637380577957032389597617696737299959902215300174546293372269088071944678122180028591798331601504506425021945503601987477093628335403232077445045822108844861401950725244454412070161779476938118821844058994221353720800483147534367571898198960995492956924892948336511967905077979,
  266669262903627496762596196248983548658901084335877713690688614502407425311440884906498725256723997077716077915836583507593547154101048191143324905970673490498308144719349618626548453451613641211631778892374994629931108952569647015888165748121155478740422411631642460428748208988173193258177063855046508362271874424369896265131242789010732780483447176057289449081404803755106259956568684692595272451268052086387694,
  392784576786138513745225525189630250980253472413874781283969754734853330036134903190827383963754903694783899680505421957260291834803933690144750561379042185152194190266381046979983038517752655252250863952007535097977288490924298756165474667617692871150211502948796851572881775532761381230625545412437075450206698075886731458826480731291013241299803047831580558474812560754283526129465271167101487191239209539776270,
  277115145761984983454366411608876500285074176278186884313830419044136099060355442995701690244018391278960169650833154871527634440653764269814315297597899621851179915806576070918359951031811385575259807365482064785630861131289884600393686795468296734832196886499483273001784836448350272173529789447542256289904253220420419509477127925295539791759844459572259750239373513329115750197023411742557564041772576462600671,
  294923320269912957984609275673145772468012701314856708920473984171637677971777473140373646040863883220545144969022673099622857415257101780311949197177870657662210066662682598144208846918858318484457356756875355989636527025057798009336955423017564551271363007805461160725538050848220840721681502405343282090645580513519557988237931765791350320245633692070315655539130243874618132139015304792198097382783633124831314,
  139848780459722333590687366411532832937761820715751997616403196663018796390891408329469464765007126201201557817531623754349351668949811215277202223191874055680177954949372109395884385578273619970504365410005884532888329481046187362363703807471428719020691439320832822240137239333959921463674228223236561301770908192513562005727288462266369958553910072926823977115857405660678808442728206019975929983623054582459982,
  249333124145765663848597206509507067358193235158653187804546334891797470407520483449596243257846446191411975505500487332928568397087014588570427209149550724590836702155353427672990845754922341164582483692675291649091512295106788329850331958924753552934848206190218923441909663616345408008955932982553615023267368576636649167297486062920946537133364212330405924831235527932979376574446533215075239150433679400738365,
  202876606603643468673121641344422064967997912039130783287107773707934691657132617903541694932759310281513143299660775811372770989207525094829877053689062736115233287070589450025653786042691102392162107343674011374761557788249060136525386108848978795951388602538341695874807441428869184022343698133274104341608331747687028384735504388302018173331017492752836794740655996202962123886602684961626442829179083516525570,
  725592505534327729707836168350673854755683217023648735044561155891966558364293092344336271946298448928064190366670807534293113943253929171350884757513884660607754394169601923920974820900198389347551579636021796339032563704495364088696841352306505598131883964169274960891521103934026502275183201178521637087735343759346206980324853385439264386369369865217803683036727578282042317060095306426629411756507011592524585,
  672340653468697056481969549209138648767691176366742889912845427566743520826514331547411316218999001898229496549748116738213058507808136306952562243893609745626243383466861324324358755339511552599840629674120597056599341379832666465189301196592083686594850353684003289902302918567041732404125227697392836805421125648854433688846833563932474910647659100732518150768412374675150482213111099169886736701723014578088786,
  78011429436663683458052508454211612973172914266016854770928312205557793170864037528335943989281776025786737092707828643451218999443217692303159351749847019605568174722346100388398155884836924821419515204109703953415953444435950331471507583680509699410886067015513308789580671475709173561289235557430414797201172321910471363244005069677274981887843753565110358647982555169372594143150260572181295298543567277980096,
  168291722305780475698441746540587717232336539022217972491580888022598473350356153865140939577726004666532522604958519716265795577273102760963921415750560373237596991381737250264464232632912520554977367171505434231602067196760645725299227963241802986308552914567230919167967660211350916002553827213978576028199237036566050681257995754758385969166853535765394440604442011509888753125946621404592960609163197025890170,
  256046007834160195645728979343616242325716644222538986407271911561000993990412466297571511486159424120841089360163069736071386140405497930178640446278576054690986000118135338825547389720560179676072969242225437588073320966417451039573727708999324640540969869279985087753931673608681382964621707900503272957936015509965197777256909931565969381202374072087883565978649334577376718447970923825818743597684444469444883,
  94878548956472948489959625853153039859384825272412239639777621905355280567648238014853744473287875457525102618955704064482731726611022818119418748677778894381642943107299288645650982645414794178622487561646290916283876345115896672092325254723329797835776150565729501785877649884372927034550299673044286057030053780000011959192418604108904656616502779691191357192658723271239105429345441655456801479187161610873895,
  227829482755991200639316339895044396097872028661441378946631928432176658584498687109016338692724279704703618577547960139907082000849764579633520809455129727273899433383605491351485016885668618907102213364722401959568282403783294996300414547631486951903976706831362234515041854884128894171262000094672188240489986050276272424010008766449995660387259400833250483488782767139289735674374531790073613070376608367706697,
  55234365929887908836390223237982888453304699668254842617468451450523363729107018440246649660951164951069880957004540760646063948360321573551368578804679601334551940642282568596659614010682885882865839945589509194430730417492597551706860513912762416682988628813595360092320734699244831971340215739755311492218317482568668766223114847676140094718317983597172933151990665577203167074105065113874240986536969974144547,
  650218391158356310682540242078503641125420903949569800390651654535887802011272646940146940173223528333055253831981120801017802785569305198691195895602111318219403811981803693979809122812054994265164000072267237232368343653430140408815103765275181399164316804650686046765459951462290842034808513754059701893783804819399818563675150766837369942291954382718362846630799171917452361447497229335947837003211437594641341,
  671944080134541639207826483659220244594290407125553989119302506741056714102336955335258128182298864825701316867431929926385136633409582807620397799558889700149953078872848035509170287871000917096701112391580782018822318646973286785731377684737451475614205050293452846239843420363850657621587177757222701606658945967353238611280124454502446966521097003581788826703871663533349367889898008996971267102644462553928291,
  816498288164990389918599441038781912904200374575995161339012257574685124951372016432148342474866787877924394723290208804119496365663556852674473225209186962498499939925705671228255664936757450285631849157627713583824078474380211219143499856750914031711370045415467642729069815042075242193911715513053191957899436639286058115477435107659344611221289448994581157013084827314955569634281630332985230766694608322241176,
  68876588116115558812499347744349127893220516743702586186206489081651439904590997378305220588771798563912886168018223847682102201874746904076994980414198433873875187847649552691362758139789161224723047154384140645227854958692547751383869955848698635353516211107832456775292916224184766486774421727208526425508616359413743656531567585952341585177355733438387222341829760427485294237580324144909204397741509247546679,
  824244068815417139394222359973348199901865204117905344445940053263714357982423575165371247781978853103139073078177985066373568334740757639728567208259624041133502802322156275339441305556755529253663262613534104673108057720975395850062773499013153573795977011775633334106370867095293533103026149051128167097837643248746800318715324408140532637003615399712204799310774207111797209364133439775160112551176531271780459,
  796322737334274290527703617176726221493268905300912242429612336415531227747882987012790880109861583258215359713598917568714850043933089104405971642755143987488617918107371395419786515259234662705762711167248048625539653476646169503090984113780279701319768232061283683369953412839396552096680914394127394747054598948601699767696747776117574042231318026110354697935990170380014606587686047074301639939800609709267468,
  618974219743662957708219789209698260325555888829393060301732508810669328055266290319503209177215219510833565126303123064133132314980280907075803814693364490336200774010024239609710090754664076946477430240624554059116597501848270294427625705554720034066113415729293119632212821086197721724864393827741726084321826191591827785983840449221787727078930085182948566472573308998651790884579818388765954762842286219528950,
  755920611980619166615507547172207170431203327892112139381437451996920501512659848666406676432177840372724616992527062287811852549212196415284723552772253236576389668997112985787529569729703459536112513907645738848051939763282044699909104315300446762421433000405811979379934868016579384199102483818065326465071837616798688664120556266075337947565118183380907022267210356785238418169665205998358013977519762033795574,
  753148222448513150194871949747403322944078669888479079113369514308769228139731025410355059522785874850572971817534499515732963977256869325892834950167599955741455221101761764561989439453470389533373246705497623857997982946605820205787332734722805441269049054287258879832681309162001750484964690232155669879684864534493533402868709152046687918764034380641856717656022056672737690374629624199732924643954702846090288,
  771322492894398244795707560540440308706353120445371616652816688759853838315580871215361775063879173114676092882885506226348146972267424370985810819706503979667178515379277779025300367630718026562467241240274285459295355647156208917220983804264055652286897587909060890852064964090739222558045626329795389696641249247768040443595306502357234108527326066605448562455256784072382894525248287507263315340778065060820173,
  778258206820373861777375629844339403412959044372990884070103108657320247303739011611089208084804094275680506977757896901582157045614040199436853900898489121201207679513927787926020047295297611825924529292013263706574603944012562750468154574781521405168328121217059197811153071670084470297866981644278101533625497703983775071790468631524813013310897490148034321722070331329079115521259572950225376168987835711877255,
  19181407240387654770142363944801281844875190223115357714865188582238708425821257792751272556028586449560383220964264530584599289073414918194931222130566118220378993196437302459641016013920101678047680312263884328426652605714625060886045711283678916896563454352849571242144951562318207622763429045149508101307636495695026219744850138879190698714613318104087320967555230404571299781622390597946210984413027227980783,
  849203033575663929723583567184055310803319143365124516843257031224283575073695901589083321499009934490483439526492435143954971478000068171396720299351718831688293423816331590906826541187760142788368743516605698726248396913778159508568621908534891558419942565549649370298485961044993744534028026666132761203418342104803889919709039269854076636488166709406027350425918758046639480881444078719343627547698637147979760,
  100853593074976776991449245637085933864043150923681967945222772543027076158552629317753803335079903953285451224110235997654142737589480488017691460707540688412489831314792697669887236488073469158051001807711209975625744585890683548299403036755886755894537397359320942900577664210777843179347981709995613260630973171297999034862319448443862455985302510088569583225096270958236497950026005351539242907576727378050848,
  66034442803323105329971354824159191806059880127716279865490999192758929200792366220738394109447624539054037441417039792673564090752865637965166390486487758334787679576771284618301580761109328672375130951877689240118366074131927303856088756124222196468937858258270251770373023327561903691586898907167229037263440182589306758817671624047097537851397804562431807206495129667893839471341389366728041647526061752479992,
  258641469423734134849493948210316754864564762950911973174968142831475865230446906849600589665200538403546766097078037371141172161538694750459361991527159976629131056276070802998052668335274014587814579331365764946620831727242082549371392892651182456216159855163921589754507720431416683919521052860310046470874283184756039971543276903845255985985883184248827776704318521593299291873303613117268493317852086411434529,
  15468137206308099211381958613353166586996737177042508677346223037860453914678102707443376632478132748734]

private def model : ClippedChartReplay 64 532 40 7 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(1449638777067/2500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-2133991/2500000:ℚ),(-1154/15625:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3766683/5000000:ℚ),(-322633/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1227049/2000000:ℚ),(-3274931/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 532 40 7 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357667233792355758693869908217262710076999147780093850966702337719673806209325978289737395629272817569874255627303481286370490792899451062782651474730737402503268168396575563680228764936012191380451876394102728486793855719923707065309422571606146 (-52449590971064378616351/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356167842187555867915312268951565482334569884778661925614610014867586764999146517611239872767024239703202162515651945735385211902958890410221360577337567796203201173311703250179649192468647475773479634334470266908843660884124110122135913640755330 (-104852337863752119782871/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3356976495219131005513725457524877882254613345441423889453659611999943960330512960626974309330110451165442591552136278546999535463238435702641020324722349065998023250655263914470735480957766895479804672690007311695229545749579926852704419990339714 (-52438800494515450888041/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353982139987865555975020601684665405509518047069960987344248168442780856759473111516809066709305092394666018599151215714224314193697171979768685483153421211261502081878685200762279952425189857782400588897854038933894254623642828691341166206144640 (-10478405320426303459503/2712500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357047238684754459287415345920712853125780853808715602867399034638059046761756376108401126394567941522460187208194909673218178068305052620624763041430642964129940617630543046958594225698060211778535685184445069650668952631926285124365392962302082 (-104879810680201891477551/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3354875914391185662870412828231631449008006703737964358358177800725579578493239828425922383186362639925521482092145346856867646239302750927377277372515074568246860201214139253591869721177148723841830650534565044621032894452702729318315003413291138 (-52405988211159772057611/13562500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357111470417534256216674850924549593880780933903087914263157147257112062846081396764414346507879227779320973761541787347712353033548703614214459870097441334153732405450692384376532269725794523596817292016855473727083902198700024095746978172493954 (-52440909107495663143467/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3354721924932876413065141801248333417878927357782521660023665788989145104230338848409217564162146383736752944833472277526974304501760561104631156793537920204552579581907625201143230682455322697236760340130687481584376386826587507029763237584597120 (-13100895819017533952931/3390625000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3345168275160304770453128241321476051100890114368478556682916923437860781089068047069014517860020041398652026427855999530620238084697208639750432634349833408924399383755951409567890233710655699855403183534637105110844294824842714794620031673237634 (-52254346133271935748831/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3318145026653010458970965793870292721629255137540284991925853033309994179955815941374928219310823026131997128319082693664259248574019327677342554847892970300414997192918227046937520570528883426881305777346732314006178230172719310361984078758117505 (-103664441763085923706317/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3347408076836468065133611067503144213030882523138677965842653299918483132710817017962653375090853786235057618407819453134337998382541485936624920066967299560394377811745293520526816086061833681558906219362289571470760059280813978514619171662368898 (-104578667429487835329237/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3337008344591931087020529009228141831975803001256951861885325230697481225577992316380587209460931181983230127570082869517426456956380452467735706391427171364459212330306502599309299775018001509088549894653531501893764896665093884816890520210366594 (-13031720782707750724743/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301289848982572197600615003977152234988335528938391121287639171178377400413335548329850118129991937069128687523165527888656314236341844242690803176271305277727304278033609177543308867593391730575705619675120516539817514266245629472937575459831938 (-12892232261553456017859/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357541062456758579381386393322230641058055274135522019997925227901846684213118241624485855630299831917188647127104853867078044463450314688662686349733298850559430234918016183693885205545309541782413300183671972699639975019662226158791352133173378 (-52447621037944807794141/13562500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3355427718632437963053646799274480980407393197399622626470421813050187842104026208466378897039020986924883694112480110313992596276108714910203270450005200521755184015235253313273236725787928152973098279428096647944750413661134088764061922486075520 (-10482921774712555266927/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352051333058644802207801744760844095036615620856395851546107779208428002837071728082378759709134237934075013264383847187095329221953870087124733708946548447360234900809363800304011220578513107695190609976620670862538531917363287800941095718191234 (-20944746156331145497383/5425000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3254256436147763697117700271867775563936605352110153404994879103415030006964276563054367910537991299663508051050349161356459479704278117616827305199176968958776140714270499815638404285055536300046951572873461010033300729025396273207625114344120450 (-101668454868080347658511/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3336806923671581414590311349950052080999538813949540867538975183077640754199679717154637149167839287429889287721262959149787903085500171494502797629116854090488127530532249346273432691816833884754659552151882548994744727828932180417421801638224002 (-52123735609105253852697/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3309899427727332630483069156926927451722250385859698517435067280272675391877389190681806944557282966601549684914254086003501155011279435708892136586999483270675225132863880815605477973319541113324854990971749265748290150001334066947005337097887874 (-25851708357161135182689/6781250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3355703998433568818450854912962724277766237737643366829578146696690779364917761043020458065831729177908539752525575931863224771113585038687392705767261989935504315147586619788159991721164505669904734038543623655982085127188841559376898734610612354 (-104837845465841115749613/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3330154771819911210401376411233155080823522655419809339611524567790569166034405767795819235486014090750665677753056221374685772481402033179800302448068732749217369457325557005205778249556612569620671894101040688121024264956353916816304325620342914 (-417002690650589580206357/108500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3346592886025116779096970586944382600917435733294050106016379049158785631415997287899779455352999717296733687466663049666945983579091848966729764896214699277127127851510104144012050055133104593025819274962164498972120872366710125490889530588184706 (-52276599834403523123721/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248827031442722811473735102745600331962849599772742746165775127939856715402248426479955855561984421884588587169086801714821659566247070310795855880236765790544843694145871601729514545142105692671236922743723554316636233375788338296964688216252546 (-41867227356753037979459/10850000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3351420294052139414872555586045014077440126437654965871649859287118533036198284547809803400758130501646632768277044813552505080877092710179068627069418459998171596104808490516839708032384007860787956995320218449873241358673767807179694984176234761 (-10470401828292128088871/2712500000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3319443830839264420110904894225302713844660148414042521521275827711187559478639859689894672909148954744424609910734845022590417941161729885996374414835708482255464027112920905239740818270415388475220710531596878170623416254524392169672867884167298 (-12986719560215863072001/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1829404715361078170328695181149698692657256919381820598574000341550214338011965861171180651812275508115984335022290074280210187724394651269911054873501132299618369321354766142772598875825710922071122337306245829059127776196320792652710675405996303 (-208951030780636738629533/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3083452511521751967553852463298008390131313495053394493986964260206906333528501567511560811822405283047701574389842689550395880668114121694935336107715977157322753122345444536511151470663414710629350490076697824512429094736283924821908197134909713 (-52450552607835705531573/13562500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314220301079838318139970290343568004743120805336098093520363428528171974488600689282481200207294591384398195509801511819926460791748617869528822207922286447610666396701166802011048364741619130946524795264279156822293438472469188792184692098359426 (-103541827347659903992323/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2457969341526312427997637406173067942474945851383597184668173183729002627350657511540309506724224528812288864297823046244670405205291431748622862961364704651697114863130788009784351913221057530217671909141348398941408776061968180947306539240636545 (-11928083117011361640451/3100000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2372442601388537663246107712618531393714490344161345550519411014868285438130603250857297002917869438411265939107018720823838907122035806524650356479284055545122861172705973908256136910171968928708805512309478481693938646938329212737505254723944578 (-104377113949958039202703/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1338328399726020937640619089679283704496715067863025166108980285704453774536316177365316660909049875484221443504887713630512337428594232332486067820070290647734893108466346282533325932646398459944368735889393864312547036446298054008456361502097538 (-52312044154516379973189/13562500000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2920806668131985560951198949227184935543456633237718959526048041082015323919027437543453567521304367066419130616692571544917031473067123352111694523131187731688187517333364835346017012156966629705218449287122061072959803625747084987755456554008706 (-26009151337854924582491/6781250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3057386644024202463299949078378471484889272520398317550688232382365250108711861670416673776852021691498401191204523183631522252391035730362425351333455475320694940057628376754170323691677425167633096510538340196490446287720764891565782835452862737 (-104043256989929553462561/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2110087932570203093185734802167528555644249529404878657145745816261537663912531931889430517068075306898425843458607068572574664378108155782230892176808533443879613974091738643920054155782090126730937330008893759982386885342293968313146086761304194 (-119718853168757339779/31000000000000000000:ℚ) true))))))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3234183785231873704878696082242550964286789215278378001578070730480304041827071959470720935277589935465108843352282767447437727428571503445333643073968005948629897461072498133895684368063491126227529896044491427475119557332876825901250633253863554 (-2020827012890046042453/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291531418235503756171949135670259896015075982449857625340494430595839550760745810343698421844730501146277674477604136581149904111437551346220629373845717526258541719862524997654103917002895577795026650593804102387526997780969922204777425636712578 (-10283298955281133594219/2712500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2996044974563003061065121204042297835298378915766472217339053773137883979407267453102556050618937352687326126000818549786079995256894642210209947692867087519085951248324738559405803265428411976823915937712182275531734274785631583776549600066596994 (-415939546408314161143237/108500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3298809243425815964303475758724162696552227841826723230434512743391381999835995488226515777744909346282997122100036333148035027077958457330806750271544010256229737606837067539839307843875123380787783639201897331996056923212866954327597808511467650 (-6441272496717461957587/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3088242568249178042489891640424138847964909671459333075080405658395670055782113848786465327889447174096114075168180867484761242475017929759732821553583939558494542885044362730813255513887514450599607895815833739261676414773527312437554677966881047 (-60412229293140278929/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2798977564371073647512143327610890689157435490088137411706357883706458603721895980731495256689469483589057541383325161622274291063158546718553944820549246977203045906912776173276455286509933141199468237574780862034391206939314028511735891093885058 (-1631016468294864428791/423828125000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3326066289189163263672702991651547094096913102342526064975286523499465151907262672325168719937439079948525999667060818789977252279235664772882512560560771066374912713065514344309893256837427034565104173559559444380122144848486411950418729417216130 (-207823829843916750940683/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2477666135222411792400614260876088653640251907336264329051356096244220705907812317142985547031338985448424194721365182588197180411990520743259078734357081896528709909619950754295873039267041165596588827932623421602255551898544636611891304926187650 (-52369015809552306099041/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2877517319354307692139163147714815250304059589618838482888439530142580101439141866812780548837796486285541197273223287368372903444994603371001496537729359908253919376431049505407310464754063361589654930019936823385474500329025392022577458069446786 (-6473071344752776411303/1695312500000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2976342137978823485503192991016608174421961753501619211645373754732974442115087998067224748964945770136902587360737951387692889126780989578145597593089580357745098883902143121840739422146931283013714524912185774656653660322469938024349472234524951 (-209572640817995792237921/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2622811592404564987891172680238998741657121289660807062560657363581354027235876990297066803228216012351571997982698513908917759708757414393541535744758560402339140503911716576415688351241733382477645254510898209020240181042079772839841164350484759 (-209784779567655993756787/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323537627044013600049515152498767428172521713959055218647195141288992018121699429235848332090319517051778259298045385037091129484429852647617428218535239848588942479963870560328876559474937133381322107868034308025178739876714808044232313211703426 (-20766583294526232902993/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2295821567558364798234360473508032826499588212726376153514016514265978654122234878394966315618715141762854669352889049268218336381770125884354821919819924827396582983476479901417075503391248524548928577564421009253529665550760744863666080142286978 (-209802699813776706673677/54250000000000000000000:ℚ) true)))))))))
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3302073731382406178650030758456363663795171167191198844544520744637661472424026689056663125795767948494699530686939759516153480051099078676327239887792795009381966397056748671220833300908571746112464168378760226491102440226780610018743300678152321 (-51581173501490170141017/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2748263746179423328331721609149482876071271271708777203911258782509574615098396400124920661343939779120028089263520524726649398987879244003904138319905861559459451456183507034507692579086152089753525826127054942579193945814418706738658925122851079 (-417867821928904604358391/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3121305084312808158858162310367321778707320746617131417181988604037792643617444065561324478127389749331654104220873180015382841117323861670274529811768844935889290433188172441182957848805891246903211332473538547391882959905230886625874051112579335 (-52266840714014075109801/13562500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2856384323908932565151113143613119758700438334696711337692335644681781943185170953595602616265651737477829277154643559764616284465278679543694913321352488272319867964238418863273987219236536786747648937667192359695265542965465595252958332027519106 (-104821666674955612963359/27125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3335916639557066556388654823892037316191407610615331351308150005660779613115948538197930371369751548174946960198071767993655168705267122170268275358864318277192108810034183211149802471815322309983484257133466785162321294942561342019858203664437376 (-52109829109071351326451/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356167269155065904424291264979789842282433778189489546776670707883073588209559971513829730307076293618365727653807754008306129357840554132636143561424351528172880372811986734944844228122509125610014546610274826087295546567648126273139106945921153 (-6553270088362094157789/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3124534877756803398048510998008296537849286307567065007820085796066619235087568028516581825325932288611725539065454772619027286540248910831300207815335935398853955207759623088979367173912514404197984630700872041604809046965715272626299814178947203 (-12961098875455220259857/3390625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3320561218148468265861396474873638988787851129848037560687462298804734419999079394168192210219189979123563130000889175654816587595003370877354822346637145827878181790278970882725591990979421490360853233206341184755163627821336167273544447607963921 (-414959716575082075713261/108500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3327732693717961524049815594424694835443009911442279574043848239471088095580387139923938513099055747574045026459895213784282131687783386179795864782745180345510192286069621130359097127486758587814399516241298923895365006820082804266360646630084884 (-207927950940569137302611/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2140509680496030632673488293433137491611807783386518494974522498300601859026112273491373439119828687756805005312237077948681522722649275208055624421670289113348849070224502252483522747543370029622355926409429018208244487969454516935916449158197525 (-418039591944079383296723/108500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2737183329477173773353588747174544927929025109874520520602889810391782782374910647610086148139550868420709856658875220111719395035614080575342051616158167957746016534745243329020222679592640051400850369426237530759226732433563085906209834010108032 (-104576286622226056784127/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1886458304556376975838324510877680406990222868163201178880267000599923232397708159519064254773639494697168295353174556453946984314215218710813560258333868563074125609323075256470951509972140956274212312227735579035277676675759207820764089745203483 (-418690781278962142895709/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2148245228411456076013721006776834985956615813708746579862012470843238044420662474154034550055762928510554392601613917371228754098246744318829214293357635145826735292660980232818418669938357185123260787077904836176262665735341214732085541256786051 (-104255766342180910488757/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2515050670703529099755354830608546899204811576361122978526962153979868399437067421326140115859982897168408771774912623451747335682656799789167130194219120950975105942816132781001685933846047448223810816352352144057224748459087725290777038553080092 (-416499993372160934148629/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2159013342406478648260617650961773969982945427730099866818016718577762213230877811614190079751200554525123435050134515882722736390161713501703005194424841581147391501214794756101049220207752152319632526640069388278070963239851436466798560952471837 (-1498350265498901322661/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2195927027509067587992040046238725882209539223946381102226376629729653781927018310741127398635428227080751169149911519256733762360024115548600565291318056650480813630474112352952986452577299277633936798673170494876508411360258353887693211508060433 (-52431476106123376139123/13562500000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3344146662417780188232650406947271195169969984923263930869332975845070377018133984429095385364988001877002067901076022198789215486694880762833705944110872951467172998469656325080601239813917366811795329779956115492284000003011192606382651599376649 (-104576358496528609496221/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313892187885264386585651550532324565565960542627708810754976583906044511200594001726217661609155417227089407786646131198144612241947319227983415398136527539704725669689093214909734778040830697656560462601860213465133434691839233085494246706938130 (-10448518242167150238031/2712500000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3067009266071064570217506350070599714694081657230140753297381113816407525561562936650522442187575274789705544536677270444501541070089777669635789946341515355788919444183420361139501343247583116312345703062951394713115469640982003065823843103420690 (-208117543517824828352009/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294032481982773942753736096876992456037074021855772377118021398026546335711241649622746340686518021480499423498267702404380659398870183326881383860003786778835961809041458053409412804727526308845063873900451482101373578528560598671110019506311299 (-466560429443329849373/121093750000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2186445241220169657434559861051426557927176086138599945719905440269629109654241472093676801031687089737206588827250540476138842622212098391008613265105576319208870006995930440005250706179521615331110471714596318721751617111150523011934078596989059 (-206274155337819315580511/54250000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3231490636715069683651631430673447648051724169591117306156175190333496542338770689480616969387824157284460412603089746441679982312301536307890519705697795956389023195174231741043790137573114928153128667306883818594826557622332590569349323952001297 (-41808966354929787007629/10850000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3277881836409810460574139362709096033055471715207101448565656902505265912228613608959290337646700338251258861550188574645244175451876110664831085923776189913886497023303747038936735414431671312492535110445267974081223963957831544630411490099314816 (-20831704563763191392227/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2502381000483223878115900545666115347696384827014251291495943253989529896396886247477068182784797839320895049795252045936026720999133488547535186280861945054345305174740068644640941866215684577260805401584941245768520947704053355833003101902078229 (-104836215949182387488291/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2211066858466647136273761792538192822401387563695337032102585761503863941641796600062973979667376568632574790763434933802090941274743447145136483650313607816062688778547736824715456490603216113075760932878196288132364088560490973566819655025352835 (-417807011385029773379493/108500000000000000000000:ℚ) true)))))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3281874518426948185396939800695983736098614920907221729205714534519418839855460014584297638925839735928375374468228484426068479040235665979353850341857871948478857325186280113975195790857148777518589720155855843181975964221760648998566473920946305 (-4101251559965512840563/1085000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3238005052393609926298850644538160073238395797995225451887121094485100888782302292412488093307993459785518319203822695469695158228801720201617333961053297628672241196777960594440540304227053167221144545159856501740194651323908195638273268422455426 (-101160734320277595239859/27125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2761067714377915650622359495934580037385954657965984356401036684503784982193512777068175527931325057450283062052584319324437979243585580603704529792377558855150952713355355659588795685253144415811872291502969965333895351298556218067964519528931458 (-11941260917547846690359/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2326392251837814656476458029366222045425050227688004793270329308362432438583556676004265361675419269415511268214509659250236157550421053845710703550831385652909031423845987291385669866985263453034869974771198283653476160196994151006108874074792066 (-833980815190261591623/217000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2321508478251288951091538549749757694075147890708290295513882217191647953847694812125293558131671714616090206687962973557483528695558727224968446076904501441370707023326350322686416715152921614970368152187064824114440829888278610926115322645508226 (-207722812320243699097427/54250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2052493452797899242023567068196595469633619142780173058762167542357884805797919451928508235805264135943631293658722736493465450993668405065128915324762337339995345269717505730205390631697237763289233971534284898602974128589439823019525415400722562 (-417777448179776059606911/108500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2885963740120913401531815523991948455922266910856223914740484116878573141343407966127709738895176603541459055959847248099089434990453630443640360615676710243215740956768517689712294986996154844843309095685455005226549530845654433172330427281916186 (-102604173135383542473153/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2672890073846032405171437568831184528148278561079098021244415127776018388121942980576134962990375080038107782770689720105531571058826166771107976796264279293269745400678342565844183441281846802902670749686145179704149903293651859454026462739193986 (-26225021458767810904873/6781250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3116698111466041377897520262245445723458825125977084109675347581288934805175492496428211942809962150760110980289637602578322964961477167716584347777992538511964199482763103591008211127304061924490775517662569691157019119790194106455100906466345089 (-416705749523440456211051/108500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2305698616030930490737977683948171732693445942574193849752020512772014911966259489612849108813341582005943826764532420079670758356452374199756149747870713863911788834521791954237518526490583681045968240484063780257704783217255242197766194996977955 (-7413914661312441583679/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 528196475481263648986223588708822663412532151036001802379222220121856634914865753705865562183623432082741490805823412144396655313880586572455334628482026096383943924365817373702825717755450551183335245577493944008997395732103916207438743013683492 (-415905775750119415614961/108500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2669708128614979716202471571693048208439778909127611637372801474484310928248454482108307265470328651316915643660230152688171537210983273198109459641684900114997321167171484443702258936725958508133323539941033661815910593558057069929425072408719489 (-83585333952022138591/21700000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3099950403434471906666380446782603660954577192208164511300790268226425176900844730208920380785817125199650523442910552323207265328340129873925445058281867142931549090098790157441966684918399014000915107175259756471670387609779122297697950862917762 (-206472182154414080405679/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2829567679661331387313408039679781539049657956422177015057682713867360000149288031200292329594691009071204171045891225348521578571600896310422537391784381697783574728637900985598920171173403348932620279977233308401165570297515644875659556743827747 (-103668121154046133679947/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 940888353984895337360840420610326773088674541792240178430344637544236516295311379169181071873707765125993307163933637011215347062148073376228686087981250936853321403819261797981045441096918693972725596431650316567878926414416529226833367633142052 (-207084796037346070978419/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1814505375720916064645883000406583996603694725273854447988512172078372452160067554694382578853513807157447735974452321896490063420357873952187206263045087631545725313655566275688862983938138990574051518020563262208168263172188916135259670764187778 (-204085939291023667822851/54250000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤532) (j : Fin n) :
    Fin 532 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough532 : ∀ j : Fin 20,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h532 : j.val<532
  · let offset : Fin 20 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough532 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 532 40 7 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357667233792355758693869908217262710076999147780093850966702337719673806209325978289737395629272817569874255627303481286370490792899451062782651474730737402503268168396575563680228764936012191380451876394102728486793855719923707065309422571606146 (-52449590971064378616351/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356167842187555867915312268951565482334569884778661925614610014867586764999146517611239872767024239703202162515651945735385211902958890410221360577337567796203201173311703250179649192468647475773479634334470266908843660884124110122135913640755330 (-104852337863752119782871/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3356976495219131005513725457524877882254613345441423889453659611999943960330512960626974309330110451165442591552136278546999535463238435702641020324722349065998023250655263914470735480957766895479804672690007311695229545749579926852704419990339714 (-52438800494515450888041/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353982139987865555975020601684665405509518047069960987344248168442780856759473111516809066709305092394666018599151215714224314193697171979768685483153421211261502081878685200762279952425189857782400588897854038933894254623642828691341166206144640 (-10478405320426303459503/2712500000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 532 40 7 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357047238684754459287415345920712853125780853808715602867399034638059046761756376108401126394567941522460187208194909673218178068305052620624763041430642964129940617630543046958594225698060211778535685184445069650668952631926285124365392962302082 (-104879810680201891477551/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3354875914391185662870412828231631449008006703737964358358177800725579578493239828425922383186362639925521482092145346856867646239302750927377277372515074568246860201214139253591869721177148723841830650534565044621032894452702729318315003413291138 (-52405988211159772057611/13562500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357111470417534256216674850924549593880780933903087914263157147257112062846081396764414346507879227779320973761541787347712353033548703614214459870097441334153732405450692384376532269725794523596817292016855473727083902198700024095746978172493954 (-52440909107495663143467/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3354721924932876413065141801248333417878927357782521660023665788989145104230338848409217564162146383736752944833472277526974304501760561104631156793537920204552579581907625201143230682455322697236760340130687481584376386826587507029763237584597120 (-13100895819017533952931/3390625000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 532 40 7 :=
  .split 1 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 3345168275160304770453128241321476051100890114368478556682916923437860781089068047069014517860020041398652026427855999530620238084697208639750432634349833408924399383755951409567890233710655699855403183534637105110844294824842714794620031673237634 (-52254346133271935748831/13562500000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 532 40 7 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 3318145026653010458970965793870292721629255137540284991925853033309994179955815941374928219310823026131997128319082693664259248574019327677342554847892970300414997192918227046937520570528883426881305777346732314006178230172719310361984078758117505 (-103664441763085923706317/27125000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 532 40 7 :=
  .split 0 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 3347408076836468065133611067503144213030882523138677965842653299918483132710817017962653375090853786235057618407819453134337998382541485936624920066967299560394377811745293520526816086061833681558906219362289571470760059280813978514619171662368898 (-104578667429487835329237/27125000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 532 40 7 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 3337008344591931087020529009228141831975803001256951861885325230697481225577992316380587209460931181983230127570082869517426456956380452467735706391427171364459212330306502599309299775018001509088549894653531501893764896665093884816890520210366594 (-13031720782707750724743/3390625000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 532 40 7 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 3301289848982572197600615003977152234988335528938391121287639171178377400413335548329850118129991937069128687523165527888656314236341844242690803176271305277727304278033609177543308867593391730575705619675120516539817514266245629472937575459831938 (-12892232261553456017859/3390625000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 532 40 7 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 3357541062456758579381386393322230641058055274135522019997925227901846684213118241624485855630299831917188647127104853867078044463450314688662686349733298850559430234918016183693885205545309541782413300183671972699639975019662226158791352133173378 (-52447621037944807794141/13562500000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 532 40 7 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 532 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3355427718632437963053646799274480980407393197399622626470421813050187842104026208466378897039020986924883694112480110313992596276108714910203270450005200521755184015235253313273236725787928152973098279428096647944750413661134088764061922486075520 (-10482921774712555266927/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352051333058644802207801744760844095036615620856395851546107779208428002837071728082378759709134237934075013264383847187095329221953870087124733708946548447360234900809363800304011220578513107695190609976620670862538531917363287800941095718191234 (-20944746156331145497383/5425000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 532 40 7 :=
  .split 0 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 3254256436147763697117700271867775563936605352110153404994879103415030006964276563054367910537991299663508051050349161356459479704278117616827305199176968958776140714270499815638404285055536300046951572873461010033300729025396273207625114344120450 (-101668454868080347658511/27125000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 532 40 7 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 3336806923671581414590311349950052080999538813949540867538975183077640754199679717154637149167839287429889287721262959149787903085500171494502797629116854090488127530532249346273432691816833884754659552151882548994744727828932180417421801638224002 (-52123735609105253852697/13562500000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 532 40 7 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 3309899427727332630483069156926927451722250385859698517435067280272675391877389190681806944557282966601549684914254086003501155011279435708892136586999483270675225132863880815605477973319541113324854990971749265748290150001334066947005337097887874 (-25851708357161135182689/6781250000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 532 40 7 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 532 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3355703998433568818450854912962724277766237737643366829578146696690779364917761043020458065831729177908539752525575931863224771113585038687392705767261989935504315147586619788159991721164505669904734038543623655982085127188841559376898734610612354 (-104837845465841115749613/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3330154771819911210401376411233155080823522655419809339611524567790569166034405767795819235486014090750665677753056221374685772481402033179800302448068732749217369457325557005205778249556612569620671894101040688121024264956353916816304325620342914 (-417002690650589580206357/108500000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 532 40 7 :=
  .split 0 false packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 532 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3346592886025116779096970586944382600917435733294050106016379049158785631415997287899779455352999717296733687466663049666945983579091848966729764896214699277127127851510104144012050055133104593025819274962164498972120872366710125490889530588184706 (-52276599834403523123721/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248827031442722811473735102745600331962849599772742746165775127939856715402248426479955855561984421884588587169086801714821659566247070310795855880236765790544843694145871601729514545142105692671236922743723554316636233375788338296964688216252546 (-41867227356753037979459/10850000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 532 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3351420294052139414872555586045014077440126437654965871649859287118533036198284547809803400758130501646632768277044813552505080877092710179068627069418459998171596104808490516839708032384007860787956995320218449873241358673767807179694984176234761 (-10470401828292128088871/2712500000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3319443830839264420110904894225302713844660148414042521521275827711187559478639859689894672909148954744424609910734845022590417941161729885996374414835708482255464027112920905239740818270415388475220710531596878170623416254524392169672867884167298 (-12986719560215863072001/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1829404715361078170328695181149698692657256919381820598574000341550214338011965861171180651812275508115984335022290074280210187724394651269911054873501132299618369321354766142772598875825710922071122337306245829059127776196320792652710675405996303 (-208951030780636738629533/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3083452511521751967553852463298008390131313495053394493986964260206906333528501567511560811822405283047701574389842689550395880668114121694935336107715977157322753122345444536511151470663414710629350490076697824512429094736283924821908197134909713 (-52450552607835705531573/13562500000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 532 40 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314220301079838318139970290343568004743120805336098093520363428528171974488600689282481200207294591384398195509801511819926460791748617869528822207922286447610666396701166802011048364741619130946524795264279156822293438472469188792184692098359426 (-103541827347659903992323/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2457969341526312427997637406173067942474945851383597184668173183729002627350657511540309506724224528812288864297823046244670405205291431748622862961364704651697114863130788009784351913221057530217671909141348398941408776061968180947306539240636545 (-11928083117011361640451/3100000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2372442601388537663246107712618531393714490344161345550519411014868285438130603250857297002917869438411265939107018720823838907122035806524650356479284055545122861172705973908256136910171968928708805512309478481693938646938329212737505254723944578 (-104377113949958039202703/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1338328399726020937640619089679283704496715067863025166108980285704453774536316177365316660909049875484221443504887713630512337428594232332486067820070290647734893108466346282533325932646398459944368735889393864312547036446298054008456361502097538 (-52312044154516379973189/13562500000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 532 40 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2920806668131985560951198949227184935543456633237718959526048041082015323919027437543453567521304367066419130616692571544917031473067123352111694523131187731688187517333364835346017012156966629705218449287122061072959803625747084987755456554008706 (-26009151337854924582491/6781250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3057386644024202463299949078378471484889272520398317550688232382365250108711861670416673776852021691498401191204523183631522252391035730362425351333455475320694940057628376754170323691677425167633096510538340196490446287720764891565782835452862737 (-104043256989929553462561/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2110087932570203093185734802167528555644249529404878657145745816261537663912531931889430517068075306898425843458607068572574664378108155782230892176808533443879613974091738643920054155782090126730937330008893759982386885342293968313146086761304194 (-119718853168757339779/31000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 532 40 7 :=
  .split 0 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 532 40 7 :=
  .split 2 false packedTree26 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 532 40 7 :=
  .split 0 false packedTree25 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 532 40 7 :=
  .split 1 false packedTree24 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 532 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3234183785231873704878696082242550964286789215278378001578070730480304041827071959470720935277589935465108843352282767447437727428571503445333643073968005948629897461072498133895684368063491126227529896044491427475119557332876825901250633253863554 (-2020827012890046042453/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291531418235503756171949135670259896015075982449857625340494430595839550760745810343698421844730501146277674477604136581149904111437551346220629373845717526258541719862524997654103917002895577795026650593804102387526997780969922204777425636712578 (-10283298955281133594219/2712500000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 2996044974563003061065121204042297835298378915766472217339053773137883979407267453102556050618937352687326126000818549786079995256894642210209947692867087519085951248324738559405803265428411976823915937712182275531734274785631583776549600066596994 (-415939546408314161143237/108500000000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 532 40 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3298809243425815964303475758724162696552227841826723230434512743391381999835995488226515777744909346282997122100036333148035027077958457330806750271544010256229737606837067539839307843875123380787783639201897331996056923212866954327597808511467650 (-6441272496717461957587/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3088242568249178042489891640424138847964909671459333075080405658395670055782113848786465327889447174096114075168180867484761242475017929759732821553583939558494542885044362730813255513887514450599607895815833739261676414773527312437554677966881047 (-60412229293140278929/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2798977564371073647512143327610890689157435490088137411706357883706458603721895980731495256689469483589057541383325161622274291063158546718553944820549246977203045906912776173276455286509933141199468237574780862034391206939314028511735891093885058 (-1631016468294864428791/423828125000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 532 40 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3326066289189163263672702991651547094096913102342526064975286523499465151907262672325168719937439079948525999667060818789977252279235664772882512560560771066374912713065514344309893256837427034565104173559559444380122144848486411950418729417216130 (-207823829843916750940683/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2477666135222411792400614260876088653640251907336264329051356096244220705907812317142985547031338985448424194721365182588197180411990520743259078734357081896528709909619950754295873039267041165596588827932623421602255551898544636611891304926187650 (-52369015809552306099041/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2877517319354307692139163147714815250304059589618838482888439530142580101439141866812780548837796486285541197273223287368372903444994603371001496537729359908253919376431049505407310464754063361589654930019936823385474500329025392022577458069446786 (-6473071344752776411303/1695312500000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 532 40 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2976342137978823485503192991016608174421961753501619211645373754732974442115087998067224748964945770136902587360737951387692889126780989578145597593089580357745098883902143121840739422146931283013714524912185774656653660322469938024349472234524951 (-209572640817995792237921/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2622811592404564987891172680238998741657121289660807062560657363581354027235876990297066803228216012351571997982698513908917759708757414393541535744758560402339140503911716576415688351241733382477645254510898209020240181042079772839841164350484759 (-209784779567655993756787/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323537627044013600049515152498767428172521713959055218647195141288992018121699429235848332090319517051778259298045385037091129484429852647617428218535239848588942479963870560328876559474937133381322107868034308025178739876714808044232313211703426 (-20766583294526232902993/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2295821567558364798234360473508032826499588212726376153514016514265978654122234878394966315618715141762854669352889049268218336381770125884354821919819924827396582983476479901417075503391248524548928577564421009253529665550760744863666080142286978 (-209802699813776706673677/54250000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 532 40 7 :=
  .split 1 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 532 40 7 :=
  .split 2 false packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 532 40 7 :=
  .split 0 false packedTree34 packedTree39

private theorem packedTree40OK : packedTree40.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 532 40 7 :=
  .split 1 false packedTree33 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 532 40 7 :=
  .split 2 true packedTree32 packedTree41

private theorem packedTree42OK : packedTree42.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 532 40 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3302073731382406178650030758456363663795171167191198844544520744637661472424026689056663125795767948494699530686939759516153480051099078676327239887792795009381966397056748671220833300908571746112464168378760226491102440226780610018743300678152321 (-51581173501490170141017/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2748263746179423328331721609149482876071271271708777203911258782509574615098396400124920661343939779120028089263520524726649398987879244003904138319905861559459451456183507034507692579086152089753525826127054942579193945814418706738658925122851079 (-417867821928904604358391/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3121305084312808158858162310367321778707320746617131417181988604037792643617444065561324478127389749331654104220873180015382841117323861670274529811768844935889290433188172441182957848805891246903211332473538547391882959905230886625874051112579335 (-52266840714014075109801/13562500000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 2856384323908932565151113143613119758700438334696711337692335644681781943185170953595602616265651737477829277154643559764616284465278679543694913321352488272319867964238418863273987219236536786747648937667192359695265542965465595252958332027519106 (-104821666674955612963359/27125000000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 532 40 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3335916639557066556388654823892037316191407610615331351308150005660779613115948538197930371369751548174946960198071767993655168705267122170268275358864318277192108810034183211149802471815322309983484257133466785162321294942561342019858203664437376 (-52109829109071351326451/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356167269155065904424291264979789842282433778189489546776670707883073588209559971513829730307076293618365727653807754008306129357840554132636143561424351528172880372811986734944844228122509125610014546610274826087295546567648126273139106945921153 (-6553270088362094157789/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3124534877756803398048510998008296537849286307567065007820085796066619235087568028516581825325932288611725539065454772619027286540248910831300207815335935398853955207759623088979367173912514404197984630700872041604809046965715272626299814178947203 (-12961098875455220259857/3390625000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 532 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3320561218148468265861396474873638988787851129848037560687462298804734419999079394168192210219189979123563130000889175654816587595003370877354822346637145827878181790278970882725591990979421490360853233206341184755163627821336167273544447607963921 (-414959716575082075713261/108500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3327732693717961524049815594424694835443009911442279574043848239471088095580387139923938513099055747574045026459895213784282131687783386179795864782745180345510192286069621130359097127486758587814399516241298923895365006820082804266360646630084884 (-207927950940569137302611/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2140509680496030632673488293433137491611807783386518494974522498300601859026112273491373439119828687756805005312237077948681522722649275208055624421670289113348849070224502252483522747543370029622355926409429018208244487969454516935916449158197525 (-418039591944079383296723/108500000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 532 40 7 :=
  .split 0 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 532 40 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2737183329477173773353588747174544927929025109874520520602889810391782782374910647610086148139550868420709856658875220111719395035614080575342051616158167957746016534745243329020222679592640051400850369426237530759226732433563085906209834010108032 (-104576286622226056784127/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1886458304556376975838324510877680406990222868163201178880267000599923232397708159519064254773639494697168295353174556453946984314215218710813560258333868563074125609323075256470951509972140956274212312227735579035277676675759207820764089745203483 (-418690781278962142895709/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2148245228411456076013721006776834985956615813708746579862012470843238044420662474154034550055762928510554392601613917371228754098246744318829214293357635145826735292660980232818418669938357185123260787077904836176262665735341214732085541256786051 (-104255766342180910488757/27125000000000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 532 40 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2515050670703529099755354830608546899204811576361122978526962153979868399437067421326140115859982897168408771774912623451747335682656799789167130194219120950975105942816132781001685933846047448223810816352352144057224748459087725290777038553080092 (-416499993372160934148629/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2159013342406478648260617650961773969982945427730099866818016718577762213230877811614190079751200554525123435050134515882722736390161713501703005194424841581147391501214794756101049220207752152319632526640069388278070963239851436466798560952471837 (-1498350265498901322661/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2195927027509067587992040046238725882209539223946381102226376629729653781927018310741127398635428227080751169149911519256733762360024115548600565291318056650480813630474112352952986452577299277633936798673170494876508411360258353887693211508060433 (-52431476106123376139123/13562500000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 532 40 7 :=
  .split 0 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 532 40 7 :=
  .split 2 false packedTree47 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 532 40 7 :=
  .split 1 false packedTree44 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 3344146662417780188232650406947271195169969984923263930869332975845070377018133984429095385364988001877002067901076022198789215486694880762833705944110872951467172998469656325080601239813917366811795329779956115492284000003011192606382651599376649 (-104576358496528609496221/27125000000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 532 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3313892187885264386585651550532324565565960542627708810754976583906044511200594001726217661609155417227089407786646131198144612241947319227983415398136527539704725669689093214909734778040830697656560462601860213465133434691839233085494246706938130 (-10448518242167150238031/2712500000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3067009266071064570217506350070599714694081657230140753297381113816407525561562936650522442187575274789705544536677270444501541070089777669635789946341515355788919444183420361139501343247583116312345703062951394713115469640982003065823843103420690 (-208117543517824828352009/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294032481982773942753736096876992456037074021855772377118021398026546335711241649622746340686518021480499423498267702404380659398870183326881383860003786778835961809041458053409412804727526308845063873900451482101373578528560598671110019506311299 (-466560429443329849373/121093750000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2186445241220169657434559861051426557927176086138599945719905440269629109654241472093676801031687089737206588827250540476138842622212098391008613265105576319208870006995930440005250706179521615331110471714596318721751617111150523011934078596989059 (-206274155337819315580511/54250000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 532 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3231490636715069683651631430673447648051724169591117306156175190333496542338770689480616969387824157284460412603089746441679982312301536307890519705697795956389023195174231741043790137573114928153128667306883818594826557622332590569349323952001297 (-41808966354929787007629/10850000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3277881836409810460574139362709096033055471715207101448565656902505265912228613608959290337646700338251258861550188574645244175451876110664831085923776189913886497023303747038936735414431671312492535110445267974081223963957831544630411490099314816 (-20831704563763191392227/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2502381000483223878115900545666115347696384827014251291495943253989529896396886247477068182784797839320895049795252045936026720999133488547535186280861945054345305174740068644640941866215684577260805401584941245768520947704053355833003101902078229 (-104836215949182387488291/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2211066858466647136273761792538192822401387563695337032102585761503863941641796600062973979667376568632574790763434933802090941274743447145136483650313607816062688778547736824715456490603216113075760932878196288132364088560490973566819655025352835 (-417807011385029773379493/108500000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 532 40 7 :=
  .split 0 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 532 40 7 :=
  .split 1 false packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 532 40 7 :=
  .split 2 true packedTree52 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 532 40 7 :=
  .split 0 false packedTree43 packedTree58

private theorem packedTree59OK : packedTree59.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 532 40 7 :=
  .split 1 true packedTree42 packedTree59

private theorem packedTree60OK : packedTree60.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 3281874518426948185396939800695983736098614920907221729205714534519418839855460014584297638925839735928375374468228484426068479040235665979353850341857871948478857325186280113975195790857148777518589720155855843181975964221760648998566473920946305 (-4101251559965512840563/1085000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 532 40 7 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3238005052393609926298850644538160073238395797995225451887121094485100888782302292412488093307993459785518319203822695469695158228801720201617333961053297628672241196777960594440540304227053167221144545159856501740194651323908195638273268422455426 (-101160734320277595239859/27125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2761067714377915650622359495934580037385954657965984356401036684503784982193512777068175527931325057450283062052584319324437979243585580603704529792377558855150952713355355659588795685253144415811872291502969965333895351298556218067964519528931458 (-11941260917547846690359/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2326392251837814656476458029366222045425050227688004793270329308362432438583556676004265361675419269415511268214509659250236157550421053845710703550831385652909031423845987291385669866985263453034869974771198283653476160196994151006108874074792066 (-833980815190261591623/217000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2321508478251288951091538549749757694075147890708290295513882217191647953847694812125293558131671714616090206687962973557483528695558727224968446076904501441370707023326350322686416715152921614970368152187064824114440829888278610926115322645508226 (-207722812320243699097427/54250000000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 532 40 7 :=
  .leaf (decodeClippedLeaf 16 2052493452797899242023567068196595469633619142780173058762167542357884805797919451928508235805264135943631293658722736493465450993668405065128915324762337339995345269717505730205390631697237763289233971534284898602974128589439823019525415400722562 (-417777448179776059606911/108500000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 532 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2885963740120913401531815523991948455922266910856223914740484116878573141343407966127709738895176603541459055959847248099089434990453630443640360615676710243215740956768517689712294986996154844843309095685455005226549530845654433172330427281916186 (-102604173135383542473153/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2672890073846032405171437568831184528148278561079098021244415127776018388121942980576134962990375080038107782770689720105531571058826166771107976796264279293269745400678342565844183441281846802902670749686145179704149903293651859454026462739193986 (-26225021458767810904873/6781250000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 532 40 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3116698111466041377897520262245445723458825125977084109675347581288934805175492496428211942809962150760110980289637602578322964961477167716584347777992538511964199482763103591008211127304061924490775517662569691157019119790194106455100906466345089 (-416705749523440456211051/108500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2305698616030930490737977683948171732693445942574193849752020512772014911966259489612849108813341582005943826764532420079670758356452374199756149747870713863911788834521791954237518526490583681045968240484063780257704783217255242197766194996977955 (-7413914661312441583679/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 528196475481263648986223588708822663412532151036001802379222220121856634914865753705865562183623432082741490805823412144396655313880586572455334628482026096383943924365817373702825717755450551183335245577493944008997395732103916207438743013683492 (-415905775750119415614961/108500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2669708128614979716202471571693048208439778909127611637372801474484310928248454482108307265470328651316915643660230152688171537210983273198109459641684900114997321167171484443702258936725958508133323539941033661815910593558057069929425072408719489 (-83585333952022138591/21700000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 532 40 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3099950403434471906666380446782603660954577192208164511300790268226425176900844730208920380785817125199650523442910552323207265328340129873925445058281867142931549090098790157441966684918399014000915107175259756471670387609779122297697950862917762 (-206472182154414080405679/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2829567679661331387313408039679781539049657956422177015057682713867360000149288031200292329594691009071204171045891225348521578571600896310422537391784381697783574728637900985598920171173403348932620279977233308401165570297515644875659556743827747 (-103668121154046133679947/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 940888353984895337360840420610326773088674541792240178430344637544236516295311379169181071873707765125993307163933637011215347062148073376228686087981250936853321403819261797981045441096918693972725596431650316567878926414416529226833367633142052 (-207084796037346070978419/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1814505375720916064645883000406583996603694725273854447988512172078372452160067554694382578853513807157447735974452321896490063420357873952187206263045087631545725313655566275688862983938138990574051518020563262208168263172188916135259670764187778 (-204085939291023667822851/54250000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 532 40 7 :=
  .split 2 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 532 40 7 :=
  .split 2 false packedTree64 packedTree67

private theorem packedTree68OK : packedTree68.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 532 40 7 :=
  .split 0 false packedTree63 packedTree68

private theorem packedTree69OK : packedTree69.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 532 40 7 :=
  .split 1 true packedTree62 packedTree69

private theorem packedTree70OK : packedTree70.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 532 40 7 :=
  .split 1 false packedTree61 packedTree70

private theorem packedTree71OK : packedTree71.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 532 40 7 :=
  .split 0 true packedTree60 packedTree71

private theorem packedTree72OK : packedTree72.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree71OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree72 from rfl]
  exact packedTree72OK

private theorem numeric310Clipped327B0S4Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (63/20:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped327B0S4Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ))
    (hk : (74512619/65100000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(63/20:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient4 (74512619/65100000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (26767/125000 : ℝ) t a b) :
      (receiver310Rule a b 0 1 2).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 1 2).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 1 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 2 1= -(-((1:ℝ)*P 2 1)) by ring)
      (show (1:ℝ)*P 0 1=(1:ℝ)*P 0 1 from rfl)
      (show (1:ℝ)*P 1 1=(1:ℝ)*P 1 1 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped327B0S4Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-2133991/2500000:ℚ),(-1154/15625:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-2133991/2500000:ℚ),(-1154/15625:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (2133991/2500000:ℚ) (1154/15625:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell4Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3766683/5000000:ℚ),(-322633/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3766683/5000000:ℚ),(-322633/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (3766683/5000000:ℚ) (322633/2000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell4Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1227049/2000000:ℚ),(-3274931/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1227049/2000000:ℚ),(-3274931/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1227049/2000000:ℚ) (3274931/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell4Anchor2 p pBox)
  · change rowOk (asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun k => (1:ℚ)*coordForm 1 1 k)-(fun k => (1:ℚ)*coordForm 0 1 k)) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receiver310Order_sound (σ := (1:ℝ)) P 0 1 1 hOrder 1 (by norm_num)


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ : ChartParameters := ⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩

private theorem physical310Clipped327B0S4Grouped4Support16Ordered (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ))
    (hk : (74512619/65100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((256391473/108500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped327B0S4Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ))
    (hk : (74512619/65100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped327B0S4Grouped4Support16Ordered

#print axioms solution
