-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B0S7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T21:19:39.310543+00:00
-- url     : https://prove2.me/submissions/7ad89495-3a85-457e-acd3-27436cd42756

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

































private theorem receiver310Coefficient22 (K : ℝ) (hk : (1781507017/1559300000 : ℝ)≤K) :
    (0:ℝ)≤(212163/1000000 : ℝ) ∧ (212163/1000000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (212163/1000000 : ℝ)≤(2*(1781507017/1559300000 : ℝ)-2)/(2*(1781507017/1559300000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell22Anchor0 (p : ℝ) (hp : (⟨(503/160:ℚ), (63/20:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (212163/1000000 : ℝ) (3/4 : ℝ) (8533667/10000000 : ℝ) (366437/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (212163/1000000 : ℝ)
  have h2 : (⟨(212163/1000000:ℚ), (212163/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (212163/1000000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(343/160:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(20/43:ℚ), (160/343:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(63/43:ℚ), (503/343:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(107748618847/200000000000:ℚ), (5397126326571/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5387430942350,5397126326571)) (right:=powerIntervalFromScaled (3/4:ℚ) (5387430942350,5397126326571)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1143013511021/10000000000000:ℚ), (45802820513/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(11143013511021/10000000000000:ℚ), (445802820513/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(5859146571959/5000000000000:ℚ), (11723185911057/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11143013511021/10000000000000:ℚ) (11718293143918,11720013038174)) (right:=powerIntervalFromScaled (445802820513/400000000000:ℚ) (11721462617314,11723185911057)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(213252610593/250000000000:ℚ), (1365386563/1600000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2020286603381/5000000000000:ℚ), (4047844744929/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4040573206762,4047844744929)) (right:=powerIntervalFromScaled (3/4:ℚ) (4040573206762,4047844744929)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(428630066633/5000000000000:ℚ), (858802884619/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(146250369101/2000000000000:ℚ), (178924243/2441406250:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(1365386563/1600000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(178924243/2441406250 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell22Anchor1 (p : ℝ) (hp : (⟨(503/160:ℚ), (63/20:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (212163/1000000 : ℝ) (1 : ℝ) (7543509/10000000 : ℝ) (800227/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (212163/1000000 : ℝ)
  have h2 : (⟨(212163/1000000:ℚ), (212163/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (212163/1000000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(343/160:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(20/43:ℚ), (160/343:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(63/43:ℚ), (503/343:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2121629999999/10000000000000:ℚ), (2121630000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12121629999999/10000000000000:ℚ), (12121630000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13256431005113/10000000000000:ℚ), (1325989016099/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12121629999999/10000000000000:ℚ) (13256431005113,13259890160987)) (right:=powerIntervalFromScaled (12121630000001/10000000000000:ℚ) (13256431005116,13259890160990)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(7541540599951/10000000000000:ℚ), (754350850251/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2121629999999/10000000000000:ℚ), (2121630000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(800017939153/5000000000000:ℚ), (1600453394419/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(754350850251/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(1600453394419/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell22Anchor2 (p : ℝ) (hp : (⟨(503/160:ℚ), (63/20:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (212163/1000000 : ℝ) (4/3 : ℝ) (6152443/10000000 : ℝ) (1615267/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (212163/1000000 : ℝ)
  have h2 : (⟨(212163/1000000:ℚ), (212163/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (212163/1000000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(343/160:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(20/43:ℚ), (160/343:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(63/43:ℚ), (503/343:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(18528378612837/10000000000000:ℚ), (18561722845279/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18528378612837,18561722845279)) (right:=powerIntervalFromScaled (4/3:ℚ) (18528378612837,18561722845279)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(786207278327/2000000000000:ℚ), (3938110804023/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(2786207278327/2000000000000:ℚ), (13938110804023/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(8126854169807/5000000000000:ℚ), (203414101647/125000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2786207278327/2000000000000:ℚ) (16253708339614,16261017133301)) (right:=powerIntervalFromScaled (13938110804023/10000000000000:ℚ) (16265802696594,16273128131760)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(768137502439/1250000000000:ℚ), (6152442132623/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24704504817117/10000000000000:ℚ), (3093620474213/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24704504817117,24748963793704)) (right:=powerIntervalFromScaled (4/3:ℚ) (24704504817117,24748963793704)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(5241381855513/10000000000000:ℚ), (1312703601341/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(1610440787129/5000000000000:ℚ), (646106635563/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6152442132623/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(646106635563/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def supportWords : Array ℕ := #[947002234262542370280718349224736469241438296900612924517757209570743754697051864253353535701719389905263582515504325311644820102583229771536131026662506202646346023255932172034149631760382921175461967149719898804863403852341173163433275169937058226638196822370480255236294121558027889282252922500140162532151930461675318224277073772840937598503025168309272542048332916390154499952134727004812012786850274884838384,
  863925746422127482676537792204506084290817813729922882266255691462648172443853757354410222327502676744076104047427630229600296475852981059540626804437516502323003100352086978893752877274880285849933817865113721873058793846311427020023617625377875691987433308644944182567822782756552469937330422850585504453127181552094964793983085667237450210941603825895957994689465373975599186516897422088731316827302805853187546,
  966313911246948185224398439829281424857825194713555137235493662370576728241193136768907071391687800722424502632233337482428879450617023352016452311801700848877298598103586262753877226461130233455637767462952735704440769267689028725127944612834941749432029247143710744244580815446561648528037169440047628310293368161149595367423813868177111604200115762474456678931065285449966110876545119725018072740314655997518663,
  925218028218356886674456595885313264925096788821307086697889285198236837708630891052077341275517459507160101870906491783095129110835146897768197678863330148859834340261595296276502975037723912878918920552209515772983300064178091715182211830382506994138382334915559593661620014267660139951837942320031863425284864929160641181459011753617579836737470866765545525909764673824003909260034096205970817295951056087597824,
  998884151441258033776730300241984736779826201693202789472984499004569073553226000825573831452012580048080957967044049182714609521746721410794629944200540859604773906399814533518339378607218417351015742895325578807337545220309640034846399235457186261657736191538149779719617141348587452006612911357720093527151081138264661456472837465263589060298400306501271318081568517138643703484624664016857512748963317430463613,
  966489655305840305985200643468569101230462111208649836860683395974351425065009510743661505359199055721522132545251364151271535990771668811386954934718859644150003006061790533833467007920772958646678769677317475055788331573064174726848759383145246158545893386676470457151372388405212566757590411797202720762786968697717207696987735766253441037853764603880397325494003047925591938823555133979081191446439844437919494,
  798872452178567526255220077251536540260005202835950156904023867142664092155873599262978451875124775865666372908583855953348047847682734246793460331053178953644392167566490414220184801365038920664726597654866719078393996886090996416182305283200092664369120820916200292413572983411779950547038314934714415237447630126231514340826266937869739477017406206262013513455521871206327889684305015229073307091350449901647130,
  1050881079880403264127371185851452288331353827733149200386324069074359693553933230795977302776168362016878994974741330413715009904964306606727862072570066260000156835766509161264172547297012459291315036065990474726521562321467043176527379824827525223984320346932168464555035810832864358577710316648568811988803114455839964721811997206363939903341299399315332050273855829119890459156144847780088757168855482781092185,
  841362036542632208610303384841555131457591289347539203455945106741023279703414782714918306647074550055247454770100637989060965563209395006319477545002800964774584085253640258262132531432571216738432344217169972661836968632704226580764993410319696582265145470634317239437706805293078175581277859231071868610227608312770309493122636670028581179491261700737066001862814525433950568231197119111191101748936526875555803,
  907797232917078518671948730591342526513329858267246433684378158128978610734228535751027274455912398452705446408265173008278118772060547420734500297325693858525523999569150913270187358168446746976228190787305924382107771866728481304596240315978162975103740792485728365096032800577998754658558321148630952217675391394725023566577836120481031998648133812205794134419585257199150776274486268323231664489701383180354616,
  1172895852820707973621101589003001225917264575592778721459951044696531410072576272217986343414191525776441037899137065730297972063876109282271727453540888102077418134798344875510352920775837573976385022493955898790354193331292142380269935061764710308870643391262997120848489421455354465343159095740309206035371086640206514399778364392937400577078885649719027621682624683836564181812270620745518900126523673165437274,
  990727183431652796044945997525401074590081383044552601189510496256640781098383361296687892356284733905608493748631709526251855481433012351117194958267537124034648828524828732396786810475274062517021056267320546605782309299340945735153523627727096939305899611618270938421221562589228515242211115966273024957828085648467042082437298642034321761383197139332481718680937024096648344917232431416893443975786185703904062,
  580648223943431307852620517815144798065347259140553701057532692926715645692184383752555433734921027130986462299738721070483766720390393489024200375542789632756640555447397608241405656117063761547562950579720824098333692757924184759011638840889047622921497293588604748306534777062615740270426764181832170795727275691915543165247579712958170728469576850300326421562894041870193638035563479094936384054903422992579668,
  745685207755323435744495005888084282925466160452104117123612206648342280171897626747440494550708059466759961207311561314294992229028923727507753961174879478144616119648987120985732597062367489201437561811064180983892381397501145127767667500469130616056523721885829445454430211718689708343938006610141546478096281701443121920927686571302539221690479503895683169527724242198119108224052243816071526924816003308707550,
  614835667175599259582193544516555996098633528781134790794556430389399150900199463978117199248724024432298231767975112505446103477993524411283934734076673134545261324102872042847215660723522234503137085560125635842028857942830909212663286506571114061364609467674731471819299318203646852734043942161509224475610963866151119196090085258908754778939471635501537495882405799424541402281672131252212389461624349634235829,
  1166573366805425789763172560761328869963537358424236814640781737025724913127920572931236366461849210762727391704084777219530565209624167923944227838938983957721118539157173416278703688219921602146977505383863103352871917684307908180757824220456023337806523080431796830899636269698562028318245579636831957974929805578690900417112744650508333099059208216372033777945733198757822588927464475255861691589308507716768728,
  693704763047913197033171593581452675036032077365347451461410018352275961961244250563859815279893792144684915212512332518189250583166574497986955429196207246229959234727854943038347635897970325756672115523857111591086953433274486981404775299764087079583282930720922613047218291378057358111183009372556807890254816743627992405301881204608763025956175811082990515021250099321476137246022943647828036804540530512726710,
  1087006960288351141477933049597905009718902850414547412847634325858821463916634368881649895639772149093641526809089130486081401319096681509965582725290259963951078022792672864533517614758623064119360448861463499038157632984836666340028497977455302555821345053599448500088752769398408790837220778848768743471243496304359112241961246640071896877100365817910927125146740889130194300021134634817050013653237974088014548,
  584449417029755525514641767644690223597264378000499250734936673106559926193110162416864635686890668709064420852120354421342441247444709171304872204124895644020761037102484553119150025835986962441058744473453212133197288207967159606845060871975630488026445974350064246782705200719451257552643236557736175972217701645157712913329452356648637888836620146140303677878919503714438250126175512597857191917781332139985211,
  1090549371876884567268194479937885228426620051676071067683012165791770181580881235779004568724240228780837908176059053514463509752872335502624453093005216879356779812848443876750458165054491554322015899680770283658768457316242337837169175888275426196048005338373538420515177916074765372491713415554628636629831178061538880084619219314825805702148234375084314464902195506095763215785696781596413869784026990907246843,
  660248974148764288165424867942365759199282148998007471994791012411312399343345799914544994652733168890698405953927246764397168446494145949050937777028442735111098833380215890236639041830908052931790431875116943346519481332582670377842203155100124875967378462983123454287784142511815110469578149236243598394253244591796525102877954304319115592555554490962421975570915565081772318310446797559004088499850147093083484,
  638764888407468054133981491925652232340631728966235933598462482601931096195820639328684597407286196911369115706715434090607742408635980181029187734487431028491540368428703736286669567417668826975369928555381271335860098888112950264939221875845553270744628165974073216070128757963667287725297146081179689125808692556524845370403285413064478016409717761438871218300422729509781598906507985836351301644841187243463839,
  1024583668332071890486934109832347474019173433908605307710657426923294371548877157402782592860896209426110026801297673068160658535533790275021680413711280601915628533834776510597382948906639607645724623326445109456755463991172695438737364965863158632611435174651996630482279813576098790235569361491078186901013676699277844603470788194859215173001517364136389879079309181331798752512446365448565164392523035408983540,
  1002214591052694847377625294394726165031311278981314472557380428130887693343692102510554100775016528146557028209613696067879094098619529919451935549290706968148216479807100836420695010772612851342941624577986094623552699596486562175002671051121790330083762831490152007924411888953956189044923823607067128462312548428690188849560801712432534193524472354258339386831343065131208330997519570185790811245266385405190652,
  1088884153656147151338138424067211461335110128302785689990746694590185535777519274683154833293985670728882239864442505709855473735175772581630593143116162567460717152558262221860710291510041342798762899033827452844379997796849702126319126140097056359982164420707498813060498905129165913813520882224112111276206842288770568004953260174303248944821265216951173920192611221410787434371636228437602235826122955451686456,
  1023509731443008456781782534738260194686537969022151646076269793331721593233957163168198069548305565355635271410989327013149578699498747028478434853590988596436982306595199583055641071514147129782422289141335332467337532978901388799375168769991147126601011715892691197372296292960073705924837544589208015654248238180426969023264151685125755847660950532706583198168671204179675263291686931606452242054950559000431995,
  1006295269524357377258918016220384507421994696688629651606094107885442757573735878808172842780428012591079965400404206002178744955056673658052086666095945131224250840688126857005090597433186693837237837612407631399895774816919632492127601100132965770954778691507793806730443674145893194219282992178556407496763049842251056112773273732309426710168038344422065727577777342355155715306656884962308616361079951010385119,
  645949921523201663745397512974684641109512484065856833632104360099436443354528037519907294212376788567795026197013321032936036535158640177480601589243918237110122992258391146937226218997985653029437489304830817105925861273791713284879761476781872668021995696740223024768589386560835754697247327805098020123037877577682299460154589614656897886788634509905325061401250385452232152124922168246051345985914182652030394,
  456467161927925424211054506229110304098381722031468638897800913027097701188474275474542841510863279297048736292442686034530929078370083266740721084208993386784767130905277143654424926696925474865081124626966376626320412417994072001593947315174313713933557774218814976432329258112553132639977403391115377847066502695001282056241643502931905478851682146717044751565726874994595736090652052700634191385979272603887724,
  629772901360904164746923489607069256266974650489605269770659564143349531156999399886313163214786961485784262589112499216868745894204431118643959662436389080384817164912237930471209408873606289754923067913821627773430527489889537610403765954890840837696305996350510141214770503776469293156585042582318315161613086198413766556167350301538193011569085406325602450487205533543540326133603595087327226042761399888818460,
  1080479584431161125574014004652555096232984653241769963627602628442074367143583963707795559726176828215697715797210850646340453937985529387493678932530695532337904059273155096075129598076768807242944994288376127767416364363185224589418346081462927065763282072802233258405299631149565429353048694981767301507470413426111448831840038841912770557534023999521986829431520413608458342293888321005095975712371683784515772,
  1069531424351660937239394826644026048746349625361570800840606437647183430250796204421532235670528956905789877036991710740033484434578426020180659703622660418549496373654962514662465846005403160208473510076432349610524788534978218124118764785953539284481092582993241692429179609600913456893395909936757023938220041829142277161179435107809316197373473674567661412663120885388698120358010704002104358097001126003002381,
  785598517266204847766354431868882637716841133068884521896134415675495598655188531109752805818763271057049068670556573479845111427044827374563936340648255961451349024694511462329001224990637322275119450610891466425117759497540527454392886677801116148561032715161381398144857138592267209796379682116340328290912921660149234450655453601014525108215839293827486983839821827432367529197433163923167472876785405576903478,
  875765396230014854026836627578432047379769624049589257404817788712073230720357892371435537887664862368821973260939297900806690025599173436310661441478824675372883895092786916451475934510857206875524076320533634349111579117256625650303512754703817672613710291142038076641062816667991814093825510277426061884975416644597627050433862283169182358779800093722112038714059956971412300902783114037857806645698401630476648,
  613675154671595853211481434979423365647365048246857149273061735665821479204020395996315728990485585610241067723499763872657948127901076111447214939762983877980194679075425965831142002194272862829281045291573540797814619859011701163793136631890555691591617597442682301277182312964340471796297230237768842593884722194656628153704610107818207302377113342585961691216471849273477522879982027217558521196434120761462414,
  955485562982051457367709084378461567211408485124683356755923794313682763256317287012676597433729207524786605791846042489656631943846191777570462317711484863966748577992146172735042328653493280466386815754517820968586468434310746814058256614248560011215088122277429095853339180390807464047807592168094631726584432922114131775385819630826388838581815741358242220944767733092565612185966788151407472023130900430184668,
  806492918656934779204061011716347964090300461597038938016488268374746846821503958965319592972873223541166977389955099054130125053511820058772808696260255416496876709806957812529633153745750901992513281830462704684337519373718055470309515984577475722764167735060799121663448645222735522755286172182458872762443356070016193253998601308157734791735267309958758067986865627041664155291954998250950493098160893371390683,
  422363847077596812310808728107827599607754606510544924323509865381895549703718007735524765377132640844976106007374823400518863225587979563152244432815835791663359959331843248702251937948160852744539820942492889525247656648081285316770772878102494341509363714227131004360039976725831914]

private def model : ClippedChartReplay 128 603 43 7 where
  core := ⟨⟨(1781507017/1559300000:ℚ),(18467844417/7796500000:ℚ),(877/1250:ℚ),(2466802178389/10000000000000:ℚ),(171620074319/1000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(921039987/250000000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(921039987/250000000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124608314743/125000000000:ℚ),(2246251281/78125000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40545220431/2500000000000:ℚ),(2282727117/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1987533852797/2000000000000:ℚ),(35904814659/1250000000000:ℚ),(35631781363/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40545220431/2500000000000:ℚ),(40197235597/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1987533852797/2000000000000:ℚ),(66935935951/1250000000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(124608314743/125000000000:ℚ),(2246251281/78125000000:ℚ),(40197235597/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9734249764919/10000000000000:ℚ),(306295455513/2500000000000:ℚ),(40197235597/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43355084493/625000000000:ℚ),(9425977711/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7595053269/62500000000:ℚ),(-55764918683/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4745540880251/5000000000000:ℚ),(7595053269/62500000000:ℚ),(285858564767/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43355084493/625000000000:ℚ),(323562475611/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(389569456577/400000000000:ℚ),(7595053269/62500000000:ℚ),(9425977711/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8226879173501/10000000000000:ℚ),(529990375611/1250000000000:ℚ),(323562475611/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8226879173501/10000000000000:ℚ),(529990375611/1250000000000:ℚ),(9425977711/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7991100161181/10000000000000:ℚ),(2107585860841/5000000000000:ℚ),(285858564767/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40545220431/2500000000000:ℚ),(40197235597/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1686741336009/2000000000000:ℚ),(504136937293/1250000000000:ℚ),(220148722339/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4745540880251/5000000000000:ℚ),(54946345993/250000000000:ℚ),(40197235597/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9734249764919/10000000000000:ℚ),(306295455513/2500000000000:ℚ),(323562475611/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(889386468627/1000000000000:ℚ),(749294880901/2500000000000:ℚ),(69487175871/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1479558141061/2000000000000:ℚ),(1267252868271/2500000000000:ℚ),(220148722339/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8757023369889/10000000000000:ℚ),(198727163257/625000000000:ℚ),(323562475611/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8773541981169/10000000000000:ℚ),(197350612317/625000000000:ℚ),(8049426771/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(286663631229/400000000000:ℚ),(165631606177/312500000000:ℚ),(8049426771/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(286663631229/400000000000:ℚ),(165631606177/312500000000:ℚ),(69487175871/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4259940561743/5000000000000:ℚ),(197350612317/625000000000:ℚ),(285858564767/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3486822902469/5000000000000:ℚ),(1318183411573/2500000000000:ℚ),(614377491/6250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7194068532097/10000000000000:ℚ),(1318183411573/2500000000000:ℚ),(25328269241/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8757023369889/10000000000000:ℚ),(198727163257/625000000000:ℚ),(9425977711/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4340155698477/5000000000000:ℚ),(749294880901/2500000000000:ℚ),(614377491/6250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(903537315181/1250000000000:ℚ),(1267252868271/2500000000000:ℚ),(97410226549/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7157803381533/10000000000000:ℚ),(504136937293/1250000000000:ℚ),(1496052020851/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2667600787889/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7157803381533/10000000000000:ℚ),(504136937293/1250000000000:ℚ),(1496052020851/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2066053624047/2500000000000:ℚ),(504136937293/1250000000000:ℚ),(97410226549/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8251630456707/10000000000000:ℚ),(2107585860841/5000000000000:ℚ),(25328269241/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(237144782737/312500000000:ℚ),(504136937293/1250000000000:ℚ),(2663055887/12500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5756030557191/10000000000000:ℚ),(571651123823/1250000000000:ℚ),(963440843451/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(982336224213/1250000000000:ℚ),(749294880901/2500000000000:ℚ),(26262471921/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3152407915797/5000000000000:ℚ),(1267252868271/2500000000000:ℚ),(26262471921/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(440532472209/625000000000:ℚ),(571651123823/1250000000000:ℚ),(2663055887/12500000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(126495148279/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(126495148279/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(126495148279/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(126495148279/312500000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(126495148279/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(126495148279/312500000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126495148279/312500000000:ℚ)⟩],![⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩],![⟨(126495148279/312500000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126495148279/312500000000:ℚ)⟩],![⟨(126495148279/312500000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(126495148279/312500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126495148279/312500000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8533667/10000000:ℚ),(-366437/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7543509/10000000:ℚ),(-800227/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6152443/10000000:ℚ),(-1615267/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 603 43 7 :=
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
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3346046551639454174581246834739082365413693546807645466628172088948421349786960407166883592918811417134332794580689463374278950064130044201455231025380414096437004817054790614008458681649120407414715987914054651132030188459827948635287756980625664 (-3004667108462511787612239/779650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345154001441909414026533988086639456189997481600969220053659737817609298269723656104525303481504442363150874719652230545859659442981217785769168394215895690720568810072933309910217096356677127946949251988245793349793153568283619410503026931933440 (-3003865646570206152682239/779650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346996509273757730333550886065625848738401476827184296977053498754059572598706440585084662440525193964216414388265754681827522276887201049991365465042838724063077096934478950976647627916062858920584150899554844185817183077074805474244351979430144 (-7513800455496493265520741/1949125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335712561849716302754857729951835856668939953842977093741076866560674106552553726823669706666646274133340015586469165328334489473779033689275623974755466465005174179662537307558685195052746734129336168654050584845293545886849237608628276263919872 (-14976936954437400663175827/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335813571849601667550589307678007799358665337732394858272409565111506696374962604108791626052904963630663318823832184008532046108512163545673624644931194188448765324382822774387800811082625269941429928704904428256785323760653784207748489458491648 (-1872173839604540055618177/487281250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3347001874941621390320701433288071133480847235167512671464245375621025906887110556081739146285486755559147918752406163454594876079602366243804966472007167603366754143663528370277078292455351354342994499755726908427257337324506236645548768115826950 (-12022099612146157813719/3118600000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3346750157396779757845504905359404933784713788726755139382742969302638085972363828815890216285674292989687250191297052010398187283160131471520012654097752024560699839643393102806442124950412485303360717513455197005009963625719107631227532548514054 (-15026494583388590330295969/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3336088028365536240697679545787139628335541976753277292715433476106569038045796581482740634823845325892923463629847145832629710895773480056763825426785370540640916743425730296788186199211571667361622118158056475448866859294112719524536288443097217 (-1872327850417767246952839/487281250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333029180932178712629030365531491053089892584015897948663489742783022501359612077984748739909936536852824228952127847715252779187004866269679720774885000036134581892102566847316993995658085847590650959451785561631802754523475731472851632427933958 (-2992977878966244256951161/779650000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3337844841793149559419234616075651747749058551942345752269006559758549279713561968323236217892355028856174225892466192589467632025224118830055795620424258616978710583211752219958860292005598477762314039099660852896383211677873140309156373757436165 (-14986510736232500828163939/3898250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3338455512099316709818507627485889258124347186807736510424794543972351678924085876471276854144583409941609775849054737982150423132238297810713900474266553170144508354230610562164571529343300011449916369484625428101980236671076471421488127516877061 (-14989252521836408632750971/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3327062089422692564602769199252859230782341629592798230713923998219125317792141130376327916437001569161413597728724279864946606079548611841162748086480731416008483198139546795037239145232153678594821145836844295269128258992297331067146421597380869 (-2987619496912904371819719/779650000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346195748462389896621586930342221495177744094742420585311531813478590726254215147930134122927940391529070608072407001614394869125949174411450375238619570007188762556977503867391396458151292090702473872388038532531745129799280104620464933537370240 (-15024005176345364589553329/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3343702197580738181954467038978165219606812463743378138859137511124412633910790091882082362297616873507000138379330377023486651691050196634181551814905458398309415474658525021657034715816405113696179601399930452890333534639723831642916896344121608 (-15012809659440398610624429/3898250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3323520123506127142248058540801496051200599940196352898366999378107245019028493141540737559033883617372755464281805876512351645844312337908164234098046149399063492379230674989432687103552482522647888034481735838376222987150247789448966607899193609 (-14922194662309717410701823/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3334466632934160228374917334930674008898269623912637516722122282521068684812173045071660420705270385446989528279756085234866364952729501368723530517064784659505552968255402244141679795058564614596239518511126295111966892744442667146813219830685961 (-7485671485760170749278679/1949125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335578915044814034511304261908897047660190732144124846220428828275788635283178715529312990843428483207392933531085559646609233308163422382601256487622023258411659548761982073734721045580632671079428204814542319243412392060358605138400328117342338 (-14976337058992130282268573/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334783571995173038075429999275783814993192417470560734968914069027128191675196411751112337287748410199789408317728300130678450967031423662580709733996023081306205558589787171717242805873959923017999284605411815329205821178001082557303156542107778 (-14972765983354415385176613/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313447150015732052874713659329874231282429389952955025763742902251918079457443880781943262313154517670789333376642073500137126989800396665109217683039563022269743293443545085276636730294084895793701324039239182292082406516786688298615489451270411 (-14876968166819163250821783/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312939156713058721465723399389738838588689349960666501675009949446972195958556646503553246211802459357038208007735241854829793082429762558612200899364564506476696512473376616038943347893693176565501038030329223337323960602410450317932524856574082 (-1859335927312943380740531/487281250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3346792353425613029052857817193152682810808333835191622853824078751137662406318836996595847097902151288434067549999641063063844256345053176903422340298600534190554551065615934155174945386762545927244686552784132213450572471807583880823068015993100 (-15026684115232324827822951/3898250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3344069094656134820577386592893231502292636204214066181775379871298870184334634884242697890144565783151543354970868330898111756469245366282829926949910981708550116270058500887109080883984776157353886535760524283045856751887477189300168173883760908 (-1876807111203773240359053/487281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3329263628156660422464321089354151407080029563719907586586780565977158909153570317674239427517418465711438171054963549417526490190214381783301906865146481327117147692093257169229730163545393479260302942398609033894662907625409493417769499152359692 (-14947982238236664409342023/3898250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314959539039289650150914256226993251844791214834355500440109710920351010555171939485996421691537181285252004167488531448344484746904097805606232522296412765002577712977621730883209754461428649004163094111154003350432413166381431298520211617874049 (-14883758597120197123143741/3898250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3344311669728062065669098084780925109665946021012974491442270726064177991915254409649222752948620642560409337554745627661765551749494002047436702462631253800710900853141991166940675146343818847597999687159732547541928190168123572668952701819867411 (-30031092204482669263639923/7796500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3002412746017883658765078699214236873475340965015847747905411568700927133323488505669810866560236295684685065329437736207328263242328947957329026615770786681602659976657795726176770565446134740117801585321851112488102516499499151178623266310086932 (-14922440548327342631808747/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3207786652861053476214064080740490871249813098800565926108970809261932028042181270556826299426441724155645847156488417297018064319666082837257140097332476807646244442570783968648994827546921830167924636537378776566722508301113792681371028646101267 (-7494519426393317904566997/1949125000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3341780819640676500741368514718251874339210436482687244852008720643140997449149134458508937052287019756326596398308946964257831213957542880077800505462628239002798091379909115012436450340005177725590350732441385964083594432263823701120824970989696 (-15004183058108855518301451/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3118895013846224451633220196378075503425269688649375117656679587483871037486937697154868419256640289003823822141725206235716783635623033609453429253758258851025253189156003938078150437380698805432092051357599493874815535543033578145703725320286482 (-7513258466774883123910851/1949125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346876146403857348565391537828271538257601293356378058342696215387344007330127410615412381358386001371025864103959465853914537461431906027720626234371621349160057997807471681624169387130287799938352991195722125093846839287837499524026930230468879 (-3005412080077238200897473/779650000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314827507144132536061905456259244481758392676618222127951270217040018530710445316789259398901118305090940346702649930535713758063538381890196743228295628398120733416706795609281680809659245035329588129720101173751762767188878570942596442518368387 (-1190653278387392013592203/311860000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1881819710734916596554333331476707565275831789773666070842578361555233506226027979067355442023546639010937028628532051917519335575647236060298132347972851747883221845354264880440872725492277681231267781011187344713329102797941997390533841497075993 (-7468436390207208100523877/1949125000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3323790099949864540190461205712970511974628976942060245353678561483453629419125946621390816389753520152890728581342527884742416941844552863034877976032224564126330781816264714087764239819455846918543594067418559681813574197013035891356400421183771 (-466356454150124159216559/121820312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2583060745301579238779573463714154606415237327635337884138614010080478216953349208267196524783012641493600719789121815673460916625129390248142276289344873186369937574473930645176917447310994448933732112338062524241561053440440585202499544977297692 (-3004926092871560868082509/779650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3146748586432001473196769219370658219458829534451300269618239791294556846769725577463679686734177242344884486870121438250444695723195926790333585897474475599956823338145191789264287506776418445437051083875487917500908628162844749750729453206069520 (-7510525062507667132095489/1949125000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3318381819306171222646935655495733604662231182631924800859203407677088939852545645024294835686564569890467433543031862898333135889819287950704469626754609746116598663644336961562537066452525253297980148500405763089609889179008087739856075585474691 (-372478106757552356304201/97456250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2320573315274008686536970058729344463079812018788573528176394842682642322509293884039866730833513486428958999511386092304366149729045553603493887620134169490220591313332366328784268190354052905434220998223810965882250266438118218595267736707178781 (-598321215429720469182963/155930000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2250470447880495719702963609921435629260571291354861225769237712323566688992739562712597733720441420154009734621346690682681431493298623221908879694309746685388614567774516131404031679930990949540874139947049695381883116881171511715535197199597854 (-29968191500838473370914163/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1249411286812303564021930616200019822977964503509766249838625417297701909735144501864038641691611740424030504301874867242999176049757116065084108864223659066681610384956206524779621519333531514360210151197963578434763053182089136470485303723471129 (-29877503362237203720235017/7796500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2840741422518710283207895050827689736643480745890204502967436593414017626675549119920057265655333273099179834871101629579945434086766531370671826287214052385904366877211949314777139156192466632482430699740978579028368865187565144149350897691984000 (-5967454893108858687985749/1559300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2066640765435303332198112674918692529303153702562007561814296644209292943981176427785668466759231912147818482471222519019366192724974704936173001653944781880133460874188010762956472442590276001981517330508796284827858027306338484814327427029336192 (-7494525203013826190997051/1949125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2226590777474332760924666108487694118681135004696966056647866539330646069927118190333427500556617490581996888722138409314502811473383332724615082028479493512004452418542087001358601634477730675388847028243645410390479283200226829387766899120918812 (-3723944645096139600671283/974562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1405551049541569740253958583549048509335648284517543363712413080492637349390317082040896940955917659645009315759321009886864443230329877812045938512509129930205723747625618944140007553136336701146316346761657878243390060343961741278603942332776578 (-14856348679805875791180441/3898250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2313446067393995665694572600694362012763068380775919177350039794545079405064826005555302794226868535317374883458548287729897697438492140717034945835256164977282843022837553105716266603856123932384616655778900968810337655974154145793506754351378715 (-600240788459361997446111/155930000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2041212552864830013654465967005731382764447762395799537578693401108328151523676609726132169161052531447244900257312035903936670964628896364323649490134836568536631839474771843289244125483990658447863004361362022599995319145019701021734777700925570 (-1198205601390653132515461/311860000000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2919393387682323047383305545462380947987738179383780569627990948354322881053828711486255726781679763295300120340398517707286239327741714042052957874030091224471465615605833177332436324596393032548918347653706148131763773873054170080310071002931468 (-1196306443178196179924469/311860000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3340795281898110214337516221365310557435319616228287065000276463716834305478041117843066418587560184725162111372970321305639831541640879460927754068275670789377366498780296789277472240897940776259533731945538290729421828517222894698805304228659468 (-7499879013086133694339137/1949125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3090422305701581902342519111501408945832984536903396721823741168416031043297355544165596616223205479780814245418362196255287372088838814052165843888639779802246918641214914338626465313189642257341577964552773424826434364298932575117167176422670609 (-2973011682840453824911557/779650000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3211116909319374798226565261230533558235292021867950443141557148996227121510095235658039189231369724723808112490591282396354115209778166805680943720868866689670031778626666327743953711384486404344066780081576799884993994999200197069830278065422611 (-30028796790096662302883859/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3143545517139600457219735950685499070588468201837267378957980935294931954569910245553754017850352465771131789588138455454968320853295199933173638539583908223435686905260512934391958402553248839547995969418514478893142583470028906610238731225510163 (-2999297490087421797990057/779650000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2434135722094826858240079619016200769972341269193350715823699809859559620320057666243015816043431438496443449142030911843885911642474982735764683420999518005698895184062819994989781941085373393089731046553158360571214797048897411727853428638359822 (-5973865723537647773831091/1559300000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3299957939146536411641901670628574691420537835415167791849386770717009511739835950959220491527894666260044751293376401161077160756720697753102485959019462976888893958548341375585992776209264196825322192878466968817755879122936103867244230748107045 (-7408201737071687121171369/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3158919041165506842770764823237927222833943518605664179817146556370713017351719307982215525964654221683824044595006054389659119156585297443359642878960944316276009748451182091496018048837746448608165212360205808083443480527567422631625490334404879 (-193535356103441285425599/50300000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2699538767480105476945977885073947213023040548237390665403994842741254076292186523142086104332956229210426138293339719565351918476900542837937701034054847962182916028967314223495845207736347795976829113695757671095913964958145591006028620515774595 (-30038487072619924678506267/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2495105363235147901537532475989873030967122593081556941592840936712898860824063158686805065004315648394238810789269260869091489542631574131711507818782969858723514713432168412948584431039204865711844628798944925650601101923204503669197760512184591 (-30036823806265907537416473/7796500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2731261247065109205052990172859772069516924435621193672425165947300714771404893963857069065365990817743267263708135352761658988232826353426804470846129025509441681539895648705252267467286126913662108876505390173464079030054755510826780021760127106 (-1196327819732219437245831/311860000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2549794307812187238107645903607189879114781501569470552343670936923657208491700205889898438163770235211270797708867726905405184033957880770917674976102383391612421082672002949927056830084244878031432224781307048543047546002634646211269578555859215 (-29988444227394425029015053/7796500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3345285356116851315787444130451466210152313176495176698308464459104405472354409221485994838235731394222072073921151781291714800140146595217648139477210398426390042426375712128964599619166626509070388085864751801121836868322932247795861709840212240 (-3003983594066887842758937/779650000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2921379283871409401054172892080552314004502924748675147122084660016219867345040407199353887831638505737564927060006327420842327205698430525581114437445271488742267468408303538975334360974739713999164507733641439832315490952058775342643866099249444 (-2985421874636396601886431/779650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2202575272321031327425561582163871821864702105392213831246905222390184005686401583258400613841465263241681920799576929659857414870228888482209283572638837483033976835539680639180721871856638560199674337895794441574021987829076427476246302871933200 (-3752448587888435831058471/974562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2218757423331581765076140411681421353742197596232625180799499250690920849804408544099174520199277596261279543849001388217704859682624757487265354962150344541619688758098148422325629177132917651905816032103200661651480271452991102464241808142889090 (-7472377322157382167316083/1949125000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2854990604704735128948653814601502594238124712723386708259882695156626820121347107438783437463632610311646991155672624336833496231780598052268959638876451229841904311793682603795102600850919959635622830228347862405149364201245598879193340433932556 (-3744753843637809654084963/974562500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3282752560483715771430474323315288778103399809256176366386044704309218865202184866348371943409822747366332189395177182713584393149030843062861664449657782688441770317930166115056281109577795689380836519345176469026605927694765634983280645550260492 (-938298659065194042557691/243640625000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3316221070066741521684490294814842866279237505208325878843409004527295672529185130150969201249595824956805582109158706331306935176622487047696697131611547861802934778039154598701936688981362578135666019130229472961661944719746741955320583898411137 (-5955769116761608974644301/1559300000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3027628103065133030296713221286901824392094149546686072309274854951225768561257981267909523346896453383789346118524863863133721775688708816419648957723361528450086944482952803752571704190194759497589764130968103947414658067766756611467489012678931 (-3756157544093081143111083/974562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2847990465849849178989068329566871283900137041395630419087739562503995177872689761319964130401126114604492838256296824193540912644895076743026875298046658542869786713465069472998578435701500364016198271806391172901454876216095602512456426497282323 (-5933147751503656708749651/1559300000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2766667101357132910828565387866252504662107811176446133660035033103193700600850086865903443067402315831319554756475840496633615200172613319675656658306192291277525582975791927236541794332418541296304301757733019807606737364210562073694044321296514 (-15004773443482970787464409/3898250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3321438009952529243225876576592178400860121019407400042597668263031982043125739403021674563124312048632510543944114963868593087981853329759043666096923751977554462470883969505322630925043105478349367673649189807958574453959806556802041275260883075 (-7456423273388322437074773/1949125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2647388382882140487383032253923517544827183551681024224005055029715293505176842955428777397742570783830066736370852152847647257107067017710320541751704733060786194291137311487920098995907192055348705925502278841694600901358398693218770591478550656 (-29977759610791082868586737/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2383529425635906922196389804957278263987783651925510932415788111381783212029375282137713739040285330253629885451741454631455654454822021021993824541024992760252422285696475580329804520846969021446700635926010073623357830444650839217058589431099522 (-29997009400376539455789891/7796500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2198000233012134297325644017166916224233802564386253218278159049931390528640832850693736202643253620663095570502706049991135481248126033103422614259848764453610298033719791222474402550793936377580334925601499045939521856117689647877926427655094402 (-14774651997097170711623313/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2735562402890562113974400373263214448257961823813180309900159755549138301518939631454988036125380323023809447320955193424383095177490672337184933079680494191964505593610344672088059003096036918897353662169000378892247512692191462773862598752911632 (-14972790154061435515029231/3898250000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3341168378143175169133514801227713936376517374639654175478334978983337253318355739987946491175354598506951879141031210261306758892245740022769104398709406688314567089822721326944791068437240836993152059115983881933405311978570393958395516383183116 (-937589561586994088318301/243640625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2758366100608412825799030156001206155021900763887814119855081360524389534271855066805840505295353576984749081843321880624489587411955720692252793972423957400832762321081706967317295354658177442257440919260355964311051449740505441883080405240893570 (-29781135740021095020513129/7796500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3304482212986176266207287389282751695660658076449330411279539975452655129989590305863778067047559479597599390579500425898606780455457804623850209554858796271411631315697484248555944703317605664212738332343048567575277389313851944769494661366730882 (-7418358461242687260971511/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3022351463612626047271034213135065986079144403880921865206071595298851524262552274327680406972958065899397175789094691791397688556463234705229944618057654663481702292658524212978147169892922495692837628193628695171873131032509872459753353835401505 (-30041016180249760065834117/7796500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3307207763885616035067149863933743995118641379288301163720914824241620901931090427699625313284531792536361756932895670758993443525016063635466868534976010633674599538634828252035792163852410485917780177782545266212168833635519749890452341811912834 (-371223857114258654482719/97456250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2873394116164033126250485267396698785677282018088607941713154964091670429990486970706364445550944192984101467777216528654439130758465147500738729831507378020103037758497777331904865239360419700073232237671660479729572387518907697397209692187185282 (-30039696307885849575007593/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2255831166827491476187290478659396523736753292191248809458113775691922270872973852548537850822759015641620543234028205670696439943634423692520224769005713901556815750665136091963602850413638046668232805225313794594977464802665556947592192297812263 (-14764280446710791111238879/3898250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2048319197622122816475699611658222531193481433834678087427826908170358832184428217237465771929952389106023524456544295410080731324170650819742443142683428892264834004049480884351768176219302130364740851852127290239693561207423456862124397295997058 (-29969302693722016152350103/7796500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2160976447530608492107492341019311393914637464352154642664471027528828414058855030548240060808551665056510269036941197209025496065966569915964030383740269441079178295576964856366835199278195004821139099806176129818083602210926196693698407236608296 (-30014082577704746425243077/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1545280412000616370454692609794671731484277105496007624999869190144931153404768992863833600155057427669561267272889247539444030088327227941015174446753615439201460686057782592881276304178502742255086358167558324597930759312755874366998690908971138 (-6009579540956008548218481/1559300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2115741340885098390039187485871496642053903321652852629114919380736722726933940597262938865608931880424031702972520445716486942244279279963741304393039377419982257160097879727378473355953374155715670747654208638985834688301700544337375959648768130 (-7507146695785396546499973/1949125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2039559302036377729726200622614423346843375457557041574266256913755883574649268463137791643480919645930523955678295603174052195538797319488339347451562954125661444126195497751330296474296480146254752368366653113782648575592437209122760718459650178 (-30022192486902088665095049/7796500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1211676576385734485159476471066150394042747541449991729839389558023763876793283892975561343037816046828262960042333727705844622066115454258574721534474634951120135768608203830440495137524553042460436586882280401822573863273316792285989302526759042 (-5892922528024259639032311/1559300000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2841573309413075134105007447285872220618921610348212276938012029028640594330413218811404095369759764753975975968474858222528745935377002472123714064192519657950322819848212646638352454948753434457120262001395689822326635107598112335490946465866017 (-29537913065517467431613151/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2318402069121233373783041016118452973830205208854566248720408965468121542535584277840273043588530904712011961866085766493325300846176968372439959681232787468129379359242662488635776183309558211673035319021519595984768499456247913613035493997797506 (-1187073657475301951161977/311860000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2780907609915008764197438815983404150525394600871203462947548122909139311993172008659764887811652697642847233396385958630398766117971188746973564633790750789175347399645597255175104308831472005383144470429811707579681659458280173075939120288825633 (-1478623368191203664865639/389825000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2437224966297103326468258990074110418745884308539447709246408295311255381669518838214739291318966717500650407754955010741020810099740380084175442609225190224794937171039008415729529767533467579841988140941106217738498993250859577281215666720354593 (-29679770855107716662002527/7796500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2865231320433207500832968027294489548303384407720738993098659459728297855821408981518157568430358274410618355318468219296793673710637878819982675165853046906736744017329745859233283997450406956225085080424864933565638292943254926401791166945603714 (-5651910911238402946126677/1559300000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (503/160:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤603) (j : Fin n) :
    Fin 603 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough603 : ∀ j : Fin 27,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h603 : j.val<603
  · let offset : Fin 27 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough603 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 603 43 7 :=
  .split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3346046551639454174581246834739082365413693546807645466628172088948421349786960407166883592918811417134332794580689463374278950064130044201455231025380414096437004817054790614008458681649120407414715987914054651132030188459827948635287756980625664 (-3004667108462511787612239/779650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345154001441909414026533988086639456189997481600969220053659737817609298269723656104525303481504442363150874719652230545859659442981217785769168394215895690720568810072933309910217096356677127946949251988245793349793153568283619410503026931933440 (-3003865646570206152682239/779650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346996509273757730333550886065625848738401476827184296977053498754059572598706440585084662440525193964216414388265754681827522276887201049991365465042838724063077096934478950976647627916062858920584150899554844185817183077074805474244351979430144 (-7513800455496493265520741/1949125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335712561849716302754857729951835856668939953842977093741076866560674106552553726823669706666646274133340015586469165328334489473779033689275623974755466465005174179662537307558685195052746734129336168654050584845293545886849237608628276263919872 (-14976936954437400663175827/3898250000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 3335813571849601667550589307678007799358665337732394858272409565111506696374962604108791626052904963630663318823832184008532046108512163545673624644931194188448765324382822774387800811082625269941429928704904428256785323760653784207748489458491648 (-1872173839604540055618177/487281250000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 603 43 7 :=
  .split 1 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 603 43 7 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3347001874941621390320701433288071133480847235167512671464245375621025906887110556081739146285486755559147918752406163454594876079602366243804966472007167603366754143663528370277078292455351354342994499755726908427257337324506236645548768115826950 (-12022099612146157813719/3118600000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3346750157396779757845504905359404933784713788726755139382742969302638085972363828815890216285674292989687250191297052010398187283160131471520012654097752024560699839643393102806442124950412485303360717513455197005009963625719107631227532548514054 (-15026494583388590330295969/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3336088028365536240697679545787139628335541976753277292715433476106569038045796581482740634823845325892923463629847145832629710895773480056763825426785370540640916743425730296788186199211571667361622118158056475448866859294112719524536288443097217 (-1872327850417767246952839/487281250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333029180932178712629030365531491053089892584015897948663489742783022501359612077984748739909936536852824228952127847715252779187004866269679720774885000036134581892102566847316993995658085847590650959451785561631802754523475731472851632427933958 (-2992977878966244256951161/779650000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 603 43 7 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 3337844841793149559419234616075651747749058551942345752269006559758549279713561968323236217892355028856174225892466192589467632025224118830055795620424258616978710583211752219958860292005598477762314039099660852896383211677873140309156373757436165 (-14986510736232500828163939/3898250000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 603 43 7 :=
  .split 2 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 603 43 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3338455512099316709818507627485889258124347186807736510424794543972351678924085876471276854144583409941609775849054737982150423132238297810713900474266553170144508354230610562164571529343300011449916369484625428101980236671076471421488127516877061 (-14989252521836408632750971/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3327062089422692564602769199252859230782341629592798230713923998219125317792141130376327916437001569161413597728724279864946606079548611841162748086480731416008483198139546795037239145232153678594821145836844295269128258992297331067146421597380869 (-2987619496912904371819719/779650000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 603 43 7 :=
  .split 1 false packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 603 43 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3346195748462389896621586930342221495177744094742420585311531813478590726254215147930134122927940391529070608072407001614394869125949174411450375238619570007188762556977503867391396458151292090702473872388038532531745129799280104620464933537370240 (-15024005176345364589553329/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3343702197580738181954467038978165219606812463743378138859137511124412633910790091882082362297616873507000138379330377023486651691050196634181551814905458398309415474658525021657034715816405113696179601399930452890333534639723831642916896344121608 (-15012809659440398610624429/3898250000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 603 43 7 :=
  .split 0 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 3323520123506127142248058540801496051200599940196352898366999378107245019028493141540737559033883617372755464281805876512351645844312337908164234098046149399063492379230674989432687103552482522647888034481735838376222987150247789448966607899193609 (-14922194662309717410701823/3898250000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 603 43 7 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 3334466632934160228374917334930674008898269623912637516722122282521068684812173045071660420705270385446989528279756085234866364952729501368723530517064784659505552968255402244141679795058564614596239518511126295111966892744442667146813219830685961 (-7485671485760170749278679/1949125000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 603 43 7 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 603 43 7 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335578915044814034511304261908897047660190732144124846220428828275788635283178715529312990843428483207392933531085559646609233308163422382601256487622023258411659548761982073734721045580632671079428204814542319243412392060358605138400328117342338 (-14976337058992130282268573/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334783571995173038075429999275783814993192417470560734968914069027128191675196411751112337287748410199789408317728300130678450967031423662580709733996023081306205558589787171717242805873959923017999284605411815329205821178001082557303156542107778 (-14972765983354415385176613/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313447150015732052874713659329874231282429389952955025763742902251918079457443880781943262313154517670789333376642073500137126989800396665109217683039563022269743293443545085276636730294084895793701324039239182292082406516786688298615489451270411 (-14876968166819163250821783/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312939156713058721465723399389738838588689349960666501675009949446972195958556646503553246211802459357038208007735241854829793082429762558612200899364564506476696512473376616038943347893693176565501038030329223337323960602410450317932524856574082 (-1859335927312943380740531/487281250000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 603 43 7 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 3346792353425613029052857817193152682810808333835191622853824078751137662406318836996595847097902151288434067549999641063063844256345053176903422340298600534190554551065615934155174945386762545927244686552784132213450572471807583880823068015993100 (-15026684115232324827822951/3898250000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 603 43 7 :=
  .split 2 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 603 43 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3344069094656134820577386592893231502292636204214066181775379871298870184334634884242697890144565783151543354970868330898111756469245366282829926949910981708550116270058500887109080883984776157353886535760524283045856751887477189300168173883760908 (-1876807111203773240359053/487281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3329263628156660422464321089354151407080029563719907586586780565977158909153570317674239427517418465711438171054963549417526490190214381783301906865146481327117147692093257169229730163545393479260302942398609033894662907625409493417769499152359692 (-14947982238236664409342023/3898250000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 603 43 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3314959539039289650150914256226993251844791214834355500440109710920351010555171939485996421691537181285252004167488531448344484746904097805606232522296412765002577712977621730883209754461428649004163094111154003350432413166381431298520211617874049 (-14883758597120197123143741/3898250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3344311669728062065669098084780925109665946021012974491442270726064177991915254409649222752948620642560409337554745627661765551749494002047436702462631253800710900853141991166940675146343818847597999687159732547541928190168123572668952701819867411 (-30031092204482669263639923/7796500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3002412746017883658765078699214236873475340965015847747905411568700927133323488505669810866560236295684685065329437736207328263242328947957329026615770786681602659976657795726176770565446134740117801585321851112488102516499499151178623266310086932 (-14922440548327342631808747/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3207786652861053476214064080740490871249813098800565926108970809261932028042181270556826299426441724155645847156488417297018064319666082837257140097332476807646244442570783968648994827546921830167924636537378776566722508301113792681371028646101267 (-7494519426393317904566997/1949125000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 603 43 7 :=
  .split 2 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 603 43 7 :=
  .split 1 false packedTree18 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 603 43 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3341780819640676500741368514718251874339210436482687244852008720643140997449149134458508937052287019756326596398308946964257831213957542880077800505462628239002798091379909115012436450340005177725590350732441385964083594432263823701120824970989696 (-15004183058108855518301451/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3118895013846224451633220196378075503425269688649375117656679587483871037486937697154868419256640289003823822141725206235716783635623033609453429253758258851025253189156003938078150437380698805432092051357599493874815535543033578145703725320286482 (-7513258466774883123910851/1949125000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 603 43 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3346876146403857348565391537828271538257601293356378058342696215387344007330127410615412381358386001371025864103959465853914537461431906027720626234371621349160057997807471681624169387130287799938352991195722125093846839287837499524026930230468879 (-3005412080077238200897473/779650000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314827507144132536061905456259244481758392676618222127951270217040018530710445316789259398901118305090940346702649930535713758063538381890196743228295628398120733416706795609281680809659245035329588129720101173751762767188878570942596442518368387 (-1190653278387392013592203/311860000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1881819710734916596554333331476707565275831789773666070842578361555233506226027979067355442023546639010937028628532051917519335575647236060298132347972851747883221845354264880440872725492277681231267781011187344713329102797941997390533841497075993 (-7468436390207208100523877/1949125000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 603 43 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3323790099949864540190461205712970511974628976942060245353678561483453629419125946621390816389753520152890728581342527884742416941844552863034877976032224564126330781816264714087764239819455846918543594067418559681813574197013035891356400421183771 (-466356454150124159216559/121820312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2583060745301579238779573463714154606415237327635337884138614010080478216953349208267196524783012641493600719789121815673460916625129390248142276289344873186369937574473930645176917447310994448933732112338062524241561053440440585202499544977297692 (-3004926092871560868082509/779650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3146748586432001473196769219370658219458829534451300269618239791294556846769725577463679686734177242344884486870121438250444695723195926790333585897474475599956823338145191789264287506776418445437051083875487917500908628162844749750729453206069520 (-7510525062507667132095489/1949125000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 603 43 7 :=
  .split 0 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 603 43 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3318381819306171222646935655495733604662231182631924800859203407677088939852545645024294835686564569890467433543031862898333135889819287950704469626754609746116598663644336961562537066452525253297980148500405763089609889179008087739856075585474691 (-372478106757552356304201/97456250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2320573315274008686536970058729344463079812018788573528176394842682642322509293884039866730833513486428958999511386092304366149729045553603493887620134169490220591313332366328784268190354052905434220998223810965882250266438118218595267736707178781 (-598321215429720469182963/155930000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2250470447880495719702963609921435629260571291354861225769237712323566688992739562712597733720441420154009734621346690682681431493298623221908879694309746685388614567774516131404031679930990949540874139947049695381883116881171511715535197199597854 (-29968191500838473370914163/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1249411286812303564021930616200019822977964503509766249838625417297701909735144501864038641691611740424030504301874867242999176049757116065084108864223659066681610384956206524779621519333531514360210151197963578434763053182089136470485303723471129 (-29877503362237203720235017/7796500000000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 603 43 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2840741422518710283207895050827689736643480745890204502967436593414017626675549119920057265655333273099179834871101629579945434086766531370671826287214052385904366877211949314777139156192466632482430699740978579028368865187565144149350897691984000 (-5967454893108858687985749/1559300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2066640765435303332198112674918692529303153702562007561814296644209292943981176427785668466759231912147818482471222519019366192724974704936173001653944781880133460874188010762956472442590276001981517330508796284827858027306338484814327427029336192 (-7494525203013826190997051/1949125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2226590777474332760924666108487694118681135004696966056647866539330646069927118190333427500556617490581996888722138409314502811473383332724615082028479493512004452418542087001358601634477730675388847028243645410390479283200226829387766899120918812 (-3723944645096139600671283/974562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1405551049541569740253958583549048509335648284517543363712413080492637349390317082040896940955917659645009315759321009886864443230329877812045938512509129930205723747625618944140007553136336701146316346761657878243390060343961741278603942332776578 (-14856348679805875791180441/3898250000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 603 43 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2313446067393995665694572600694362012763068380775919177350039794545079405064826005555302794226868535317374883458548287729897697438492140717034945835256164977282843022837553105716266603856123932384616655778900968810337655974154145793506754351378715 (-600240788459361997446111/155930000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2041212552864830013654465967005731382764447762395799537578693401108328151523676609726132169161052531447244900257312035903936670964628896364323649490134836568536631839474771843289244125483990658447863004361362022599995319145019701021734777700925570 (-1198205601390653132515461/311860000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 603 43 7 :=
  .split 1 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 603 43 7 :=
  .split 0 true packedTree27 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 603 43 7 :=
  .split 2 false packedTree26 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 603 43 7 :=
  .split 1 false packedTree23 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 603 43 7 :=
  .split 0 false packedTree22 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 2919393387682323047383305545462380947987738179383780569627990948354322881053828711486255726781679763295300120340398517707286239327741714042052957874030091224471465615605833177332436324596393032548918347653706148131763773873054170080310071002931468 (-1196306443178196179924469/311860000000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 603 43 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3340795281898110214337516221365310557435319616228287065000276463716834305478041117843066418587560184725162111372970321305639831541640879460927754068275670789377366498780296789277472240897940776259533731945538290729421828517222894698805304228659468 (-7499879013086133694339137/1949125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3090422305701581902342519111501408945832984536903396721823741168416031043297355544165596616223205479780814245418362196255287372088838814052165843888639779802246918641214914338626465313189642257341577964552773424826434364298932575117167176422670609 (-2973011682840453824911557/779650000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3211116909319374798226565261230533558235292021867950443141557148996227121510095235658039189231369724723808112490591282396354115209778166805680943720868866689670031778626666327743953711384486404344066780081576799884993994999200197069830278065422611 (-30028796790096662302883859/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3143545517139600457219735950685499070588468201837267378957980935294931954569910245553754017850352465771131789588138455454968320853295199933173638539583908223435686905260512934391958402553248839547995969418514478893142583470028906610238731225510163 (-2999297490087421797990057/779650000000000000000000:ℚ) true))))

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 603 43 7 :=
  .split 1 false packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 2434135722094826858240079619016200769972341269193350715823699809859559620320057666243015816043431438496443449142030911843885911642474982735764683420999518005698895184062819994989781941085373393089731046553158360571214797048897411727853428638359822 (-5973865723537647773831091/1559300000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 603 43 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3299957939146536411641901670628574691420537835415167791849386770717009511739835950959220491527894666260044751293376401161077160756720697753102485959019462976888893958548341375585992776209264196825322192878466968817755879122936103867244230748107045 (-7408201737071687121171369/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3158919041165506842770764823237927222833943518605664179817146556370713017351719307982215525964654221683824044595006054389659119156585297443359642878960944316276009748451182091496018048837746448608165212360205808083443480527567422631625490334404879 (-193535356103441285425599/50300000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 603 43 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2699538767480105476945977885073947213023040548237390665403994842741254076292186523142086104332956229210426138293339719565351918476900542837937701034054847962182916028967314223495845207736347795976829113695757671095913964958145591006028620515774595 (-30038487072619924678506267/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2495105363235147901537532475989873030967122593081556941592840936712898860824063158686805065004315648394238810789269260869091489542631574131711507818782969858723514713432168412948584431039204865711844628798944925650601101923204503669197760512184591 (-30036823806265907537416473/7796500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2731261247065109205052990172859772069516924435621193672425165947300714771404893963857069065365990817743267263708135352761658988232826353426804470846129025509441681539895648705252267467286126913662108876505390173464079030054755510826780021760127106 (-1196327819732219437245831/311860000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2549794307812187238107645903607189879114781501569470552343670936923657208491700205889898438163770235211270797708867726905405184033957880770917674976102383391612421082672002949927056830084244878031432224781307048543047546002634646211269578555859215 (-29988444227394425029015053/7796500000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 603 43 7 :=
  .split 2 false packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 603 43 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3345285356116851315787444130451466210152313176495176698308464459104405472354409221485994838235731394222072073921151781291714800140146595217648139477210398426390042426375712128964599619166626509070388085864751801121836868322932247795861709840212240 (-3003983594066887842758937/779650000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2921379283871409401054172892080552314004502924748675147122084660016219867345040407199353887831638505737564927060006327420842327205698430525581114437445271488742267468408303538975334360974739713999164507733641439832315490952058775342643866099249444 (-2985421874636396601886431/779650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2202575272321031327425561582163871821864702105392213831246905222390184005686401583258400613841465263241681920799576929659857414870228888482209283572638837483033976835539680639180721871856638560199674337895794441574021987829076427476246302871933200 (-3752448587888435831058471/974562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2218757423331581765076140411681421353742197596232625180799499250690920849804408544099174520199277596261279543849001388217704859682624757487265354962150344541619688758098148422325629177132917651905816032103200661651480271452991102464241808142889090 (-7472377322157382167316083/1949125000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 603 43 7 :=
  .split 0 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 603 43 7 :=
  .split 1 false packedTree38 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 603 43 7 :=
  .split 0 false packedTree37 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 603 43 7 :=
  .split 2 true packedTree34 packedTree45

private theorem packedTree46OK : packedTree46.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 2854990604704735128948653814601502594238124712723386708259882695156626820121347107438783437463632610311646991155672624336833496231780598052268959638876451229841904311793682603795102600850919959635622830228347862405149364201245598879193340433932556 (-3744753843637809654084963/974562500000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 603 43 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3282752560483715771430474323315288778103399809256176366386044704309218865202184866348371943409822747366332189395177182713584393149030843062861664449657782688441770317930166115056281109577795689380836519345176469026605927694765634983280645550260492 (-938298659065194042557691/243640625000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3316221070066741521684490294814842866279237505208325878843409004527295672529185130150969201249595824956805582109158706331306935176622487047696697131611547861802934778039154598701936688981362578135666019130229472961661944719746741955320583898411137 (-5955769116761608974644301/1559300000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3027628103065133030296713221286901824392094149546686072309274854951225768561257981267909523346896453383789346118524863863133721775688708816419648957723361528450086944482952803752571704190194759497589764130968103947414658067766756611467489012678931 (-3756157544093081143111083/974562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2847990465849849178989068329566871283900137041395630419087739562503995177872689761319964130401126114604492838256296824193540912644895076743026875298046658542869786713465069472998578435701500364016198271806391172901454876216095602512456426497282323 (-5933147751503656708749651/1559300000000000000000000:ℚ) true))))

private theorem packedTree48OK : packedTree48.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 603 43 7 :=
  .split 2 false packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 2766667101357132910828565387866252504662107811176446133660035033103193700600850086865903443067402315831319554756475840496633615200172613319675656658306192291277525582975791927236541794332418541296304301757733019807606737364210562073694044321296514 (-15004773443482970787464409/3898250000000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 3321438009952529243225876576592178400860121019407400042597668263031982043125739403021674563124312048632510543944114963868593087981853329759043666096923751977554462470883969505322630925043105478349367673649189807958574453959806556802041275260883075 (-7456423273388322437074773/1949125000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 603 43 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2647388382882140487383032253923517544827183551681024224005055029715293505176842955428777397742570783830066736370852152847647257107067017710320541751704733060786194291137311487920098995907192055348705925502278841694600901358398693218770591478550656 (-29977759610791082868586737/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2383529425635906922196389804957278263987783651925510932415788111381783212029375282137713739040285330253629885451741454631455654454822021021993824541024992760252422285696475580329804520846969021446700635926010073623357830444650839217058589431099522 (-29997009400376539455789891/7796500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2198000233012134297325644017166916224233802564386253218278159049931390528640832850693736202643253620663095570502706049991135481248126033103422614259848764453610298033719791222474402550793936377580334925601499045939521856117689647877926427655094402 (-14774651997097170711623313/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2735562402890562113974400373263214448257961823813180309900159755549138301518939631454988036125380323023809447320955193424383095177490672337184933079680494191964505593610344672088059003096036918897353662169000378892247512692191462773862598752911632 (-14972790154061435515029231/3898250000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 603 43 7 :=
  .split 1 false packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 603 43 7 :=
  .split 2 false packedTree50 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 603 43 7 :=
  .split 0 false packedTree49 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 603 43 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3341168378143175169133514801227713936376517374639654175478334978983337253318355739987946491175354598506951879141031210261306758892245740022769104398709406688314567089822721326944791068437240836993152059115983881933405311978570393958395516383183116 (-937589561586994088318301/243640625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2758366100608412825799030156001206155021900763887814119855081360524389534271855066805840505295353576984749081843321880624489587411955720692252793972423957400832762321081706967317295354658177442257440919260355964311051449740505441883080405240893570 (-29781135740021095020513129/7796500000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 603 43 7 :=
  .split 2 true packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 603 43 7 :=
  .split 1 true packedTree46 packedTree57

private theorem packedTree58OK : packedTree58.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 603 43 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3304482212986176266207287389282751695660658076449330411279539975452655129989590305863778067047559479597599390579500425898606780455457804623850209554858796271411631315697484248555944703317605664212738332343048567575277389313851944769494661366730882 (-7418358461242687260971511/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3022351463612626047271034213135065986079144403880921865206071595298851524262552274327680406972958065899397175789094691791397688556463234705229944618057654663481702292658524212978147169892922495692837628193628695171873131032509872459753353835401505 (-30041016180249760065834117/7796500000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 603 43 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3307207763885616035067149863933743995118641379288301163720914824241620901931090427699625313284531792536361756932895670758993443525016063635466868534976010633674599538634828252035792163852410485917780177782545266212168833635519749890452341811912834 (-371223857114258654482719/97456250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2873394116164033126250485267396698785677282018088607941713154964091670429990486970706364445550944192984101467777216528654439130758465147500738729831507378020103037758497777331904865239360419700073232237671660479729572387518907697397209692187185282 (-30039696307885849575007593/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2255831166827491476187290478659396523736753292191248809458113775691922270872973852548537850822759015641620543234028205670696439943634423692520224769005713901556815750665136091963602850413638046668232805225313794594977464802665556947592192297812263 (-14764280446710791111238879/3898250000000000000000000:ℚ) true)))

private theorem packedTree60OK : packedTree60.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 2048319197622122816475699611658222531193481433834678087427826908170358832184428217237465771929952389106023524456544295410080731324170650819742443142683428892264834004049480884351768176219302130364740851852127290239693561207423456862124397295997058 (-29969302693722016152350103/7796500000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 603 43 7 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2160976447530608492107492341019311393914637464352154642664471027528828414058855030548240060808551665056510269036941197209025496065966569915964030383740269441079178295576964856366835199278195004821139099806176129818083602210926196693698407236608296 (-30014082577704746425243077/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1545280412000616370454692609794671731484277105496007624999869190144931153404768992863833600155057427669561267272889247539444030088327227941015174446753615439201460686057782592881276304178502742255086358167558324597930759312755874366998690908971138 (-6009579540956008548218481/1559300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2115741340885098390039187485871496642053903321652852629114919380736722726933940597262938865608931880424031702972520445716486942244279279963741304393039377419982257160097879727378473355953374155715670747654208638985834688301700544337375959648768130 (-7507146695785396546499973/1949125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2039559302036377729726200622614423346843375457557041574266256913755883574649268463137791643480919645930523955678295603174052195538797319488339347451562954125661444126195497751330296474296480146254752368366653113782648575592437209122760718459650178 (-30022192486902088665095049/7796500000000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 603 43 7 :=
  .leaf (decodeClippedLeaf 16 1211676576385734485159476471066150394042747541449991729839389558023763876793283892975561343037816046828262960042333727705844622066115454258574721534474634951120135768608203830440495137524553042460436586882280401822573863273316792285989302526759042 (-5892922528024259639032311/1559300000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 603 43 7 :=
  .split 0 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 603 43 7 :=
  .split 0 false packedTree61 packedTree64

private theorem packedTree65OK : packedTree65.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 603 43 7 :=
  .split 2 false packedTree60 packedTree65

private theorem packedTree66OK : packedTree66.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 603 43 7 :=
  .split 1 false packedTree59 packedTree66

private theorem packedTree67OK : packedTree67.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 603 43 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2841573309413075134105007447285872220618921610348212276938012029028640594330413218811404095369759764753975975968474858222528745935377002472123714064192519657950322819848212646638352454948753434457120262001395689822326635107598112335490946465866017 (-29537913065517467431613151/7796500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2318402069121233373783041016118452973830205208854566248720408965468121542535584277840273043588530904712011961866085766493325300846176968372439959681232787468129379359242662488635776183309558211673035319021519595984768499456247913613035493997797506 (-1187073657475301951161977/311860000000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 603 43 7 :=
  .split 2 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 603 43 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2780907609915008764197438815983404150525394600871203462947548122909139311993172008659764887811652697642847233396385958630398766117971188746973564633790750789175347399645597255175104308831472005383144470429811707579681659458280173075939120288825633 (-1478623368191203664865639/389825000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2437224966297103326468258990074110418745884308539447709246408295311255381669518838214739291318966717500650407754955010741020810099740380084175442609225190224794937171039008415729529767533467579841988140941106217738498993250859577281215666720354593 (-29679770855107716662002527/7796500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2865231320433207500832968027294489548303384407720738993098659459728297855821408981518157568430358274410618355318468219296793673710637878819982675165853046906736744017329745859233283997450406956225085080424864933565638292943254926401791166945603714 (-5651910911238402946126677/1559300000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 603 43 7 :=
  .split 1 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 603 43 7 :=
  .split 0 true packedTree58 packedTree71

private theorem packedTree72OK : packedTree72.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree71OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree72 from rfl]
  exact packedTree72OK

private theorem numeric310Clipped331B0S7Grouped4Support16 (p : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(503/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (503/160:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B0S7Grouped4Support16 (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ))
    (hk : (1781507017/1559300000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(503/160:ℚ), (63/20:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((1781507017/1559300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((18467844417/7796500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient22 (1781507017/1559300000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (212163/1000000 : ℝ) t a b) :
      (receiver310Rule a b 0 1 2).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 1 2).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 1 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 2 1= -(-((1:ℝ)*P 2 1)) by ring)
      (show (1:ℝ)*P 0 1=(1:ℝ)*P 0 1 from rfl)
      (show (1:ℝ)*P 1 1=(1:ℝ)*P 1 1 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B0S7Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8533667/10000000:ℚ),(-366437/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8533667/10000000:ℚ),(-366437/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (8533667/10000000:ℚ) (366437/5000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell22Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7543509/10000000:ℚ),(-800227/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7543509/10000000:ℚ),(-800227/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (7543509/10000000:ℚ) (800227/5000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell22Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6152443/10000000:ℚ),(-1615267/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6152443/10000000:ℚ),(-1615267/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (6152443/10000000:ℚ) (1615267/5000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell22Anchor2 p pBox)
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

private def θ : ChartParameters := ⟨(1781507017/1559300000:ℚ),(18467844417/7796500000:ℚ),(877/1250:ℚ),(2466802178389/10000000000000:ℚ),(171620074319/1000000000000:ℚ)⟩

private theorem physical310Clipped331B0S7Grouped4Support16Ordered (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ))
    (hk : (1781507017/1559300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((1781507017/1559300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((18467844417/7796500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(12466802178389/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)=(12466802178389/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(14183002921579/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)+(((171620074319/1000000000000:ℚ):ℚ):ℝ)=(14183002921579/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (503/160 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12466802178389/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(503/160:ℚ)) ⟨12466802178389, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14183002921579/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(503/160:ℚ)) ⟨14183002921579, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B0S7Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ))
    (hk : (1781507017/1559300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((1781507017/1559300000:ℚ):ℝ) ((18467844417/7796500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B0S7Grouped4Support16Ordered

#print axioms solution
