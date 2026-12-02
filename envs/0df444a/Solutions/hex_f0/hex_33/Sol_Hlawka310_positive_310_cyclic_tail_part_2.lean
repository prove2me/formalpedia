-- Prove2me | solution 1 for Hlawka310.positive_310_cyclic_tail_part_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:02:07.386405+00:00
-- url     : https://prove2.me/submissions/427a06b3-f805-49a0-a0bb-7e31b284f3f6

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

private def supportWords : Array ℕ := #[463803700678538861798205503935239792739519442813814888861822238418927341951398657076550397089950148560153728295156642146509061066826781648025421594228648698476410425219001277360862823426577917109063954809318275223492899185909326424986077385505363948714138217625647494295477122531409986815598858727641236585425443351406982247986029914074587930819192594427696471971344884615557629287543666971886449868895114400576920,
  458227483982759712402730411486216203438095199461074790328284338116307638467290720173349143437819317028678256372183924497200285327309654830370752596562515941074707162956781575332654631093931382214180335109078097607746107320806367502682508583661990274511179801461698296871661063255136714015355060204019304925182133786642213093410808194979513756109711333004755400327420454904194537611378457381493613599525336542949776,
  915423376049736202629675517321020792907244871474155590276079981062648671347982323739194712993123989498311504028936190404496717837275928439916004077478351485861408479301823135349856300751110698356675492324916837989748869427612847458218255159048689718699459499718838539198822757229818209196978181344997148232453133803899304875106652772229289843028715271357592967172410894892510604991417568012247255475391613268332258,
  459435672716778094551470277781329008749888264418916956504868054469528986352702359080240239244469154213079934573333548767564124489045867902678499910666920085894814850629402910786635203130045614112681480530657775214902299805541962334213390123835780331568546669871571408475883213691987538044522137060988213354783483886725496396158915808012921339517685194700470927214546730534084313369897333462540628100363608189458156,
  976516176001404564273154163127051066599716830135303734858615351928130153275622891106057268127721581578447189375434363494846851632337543572020183042653333499542582094596304452848278847427879184117497134597047302546492391471661975560742412858008587876457052283289603910783303833624562059224832869047334743940563725013373871688132396420486489417387848918576635021395855625626443806144818229980570135500090772737391096,
  493074564216766210059421796101904982669213158323104020624492552155565281796263817762350005607609641737529172535988020811822593539306995959796074936783394062151835812940885412487730639362908741679383184335063718559295567110019544362630150269990170067649621550182305691155910941104784848022645344037014975322644182209217314986142310047015159159753775416971842564378587865680134941062309742414924440355419855993200855,
  479037758939572558887218274341609066486273344399966240921826930239623350137475577664299937352959638684936608165480834198664027061872117655782874891108860547949235304021337285944323362586440612400151437398848150109271434854576239395425069332529536236193034600109079931772967740371465029943635528156986422562140249686715289360942296930329449585918266810421366167777849159274448481616723841631014767659341859116317415,
  1021823288341402499662469944449172016710966090183495537953176937683704644486952814042996934072556806253312947568693779776195251740126223976202234716800106010886557686759200097775054817659777493363027084903735392418692126593064818513591899622176310424963199705583228023049050282748692932542002092569018818633961979969132079412842003802974718979241689727538465810871053422766907091412311114788548140488642944706065796,
  644859755641092155055308867762812835364536773124649434120911656796565643010753562843605344874644266058940663922623190407278576815677875017913482474818703330563895926119697798426732959035670310667973376823621497676197573221830948349547456280213903457513766197379003693848818085234516359849188789429215835042831613589132587119157974043980620158507709683414967596256126714618369045814719468681200804405377784988831277,
  924579653384035628263374459899886538105970707282091884973067856368013933155931257395328688791595911091214079368474952882057910514795602367044210212740847614104270979027119571814601331600884709575750764268410320039700742068073408748096025411602441277747146385417615959963657660110416996275835941400656792189877278652288261036384632453719190736074206137131299341278020643455805505285437265566744864617570952254219219,
  830921178225744587957867313327570425193070345148213031696364278640628817412375061211574629822303329480119705053806634567492559835662418076950810072503093126390812694043292365926801255210140631438556377717753982675230621151082620103449694795976435948673274294467715893135391837180034043564840906429060669514190733959587161108648533760490213380713529300975603009933753998406554149705746554905758328508062151618023878,
  589871855202195846384757426325126568697714769114269891755066242990673285687366431595541450075971933259204670594167051474570423681845518475843675790744663077684751421260264879752441106959777840629087047302664793179554404212453803118898255159016757909000639542675158266500871773458651437011914052982450264432024331173169040044490660193133458316343967764977953770955067399222229307091598779748624129214149238290569638,
  516389096711817291841916699214334747106315909773094842918001089897104214055645930830861343180470004144450933874190642156085762608098926092273332799272220769395904363716000816073466167186834552479938265877023330368497119460893719275651343557648061365686583216748620435070402009569865070760046457583714091226489620035999820946532519797398436551084774500439842741150899484423359627976589002910411066617780448466197466,
  909894614212925912804493222529438435424308536283743707344823985420373647972999609134729804106688688600583561779044592406709644111831477253774641006519178533070825822936853426486821706904889894470496102076273534197393724842006257799962754368656374025064464747398274021587444445714257482667165898094688826112754596757394279080768089384806960827982879174592256441212218524607367604628255357939750908185237966299717441,
  998547665966421287723838495224431404803092919803870427225345155321332713712881068434138016077770132760846503619526257778182640349736577758203417254579219857901432881500183237754250100868797988751079199986180935746777545305221604314067111528004675621357624154090190096801401172805397419189132588977633766633901758122299725140579090406856876886515721202111184601892504867918647132978072105590779570157599794255863159,
  897420087830958217430425320140655888156074934172166730040893876332826126744128878730871474341129079181680984089761156192784385411944322789977854453334457764618878956713348881210593854901876731705146061569622375389694328607131027870324915831227823619241652220994051610742350268854931754948837539792987170719824369656722864412219918569400915316777382633897665302807798393210963801002035884988459954388967141665056759,
  602612677985297932053601220276437885960709995213405277708361207185734922183414257086951233721482426504322365754898702800935507887096312799110194917903235262354844338743782638176855897074867752070126915141085223877053650948451807356445225131412463479970983201639405262497932054810189516560134430943643711017722724567172825736064169164423017061051373453979931509696050513330545802589054347911325773185442275632615638,
  6184164812643333524630617172467645544059326812697816907720238963135225096893686087618653909301412395361127420673317845888444211497272663451874474785295385769738626308256926894856988]

private def model : ClippedChartReplay 64 279 21 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(-13238387371/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10079892343337/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37764899217/312500000000:ℚ),(-277783563/3125000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(318521574309/500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 279 21 4 :=
  .split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357790409730844042904261633281843277190522815737252647543217642685121680120317758752814404847609703798875766112490193113080663683275969797767294098781231772302468052923253226081803050266077951917744515833079550876901781909027540293673482178609408 (-4196121157516844864739/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357353316175383195932287381565896725730340571013983250257342868772977861170592087407611578410924543495237520068013234278159301604075165031278823220904664646071129865862795648747121825256199190231120755427648884624841767840884402109078888952185088 (-104889374514381712414917/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350314054829565765855615949924914851960168883472566603584858041263663621446074898146719755695014524965847784428086252696706922972180084721466767777743321324612845160611411431077860050728791653016052801016043545506792574454726563631180323431465216 (-26167364242270042596543/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3341175358720784994696654858832841972702584289854224536731843547204338971927657531762096885106191383364689374239256783105473575030676571042159923196404155241148269625248281021377851751172138819332259588995966463936866923476812495221157582953472130 (-1043839469790965262381/271250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3356234808848129913493837465101074188836210421461299976712255915366539047821706406627964666165807078521863531712088851738352554329517969100652847369136067100322159126967496791607576894677233064250658779394211233033944689285755731336539461777948800 (-2097088599007681060371/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355140603307853094305497514636412960878691329155955715646738904051694256459836430747786297247371434954286915928721525291251394836480354501500898500374571503714612930962643683137333369877224687840390588985258358683176981940564498177617948124315776 (-104820245120398646750067/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3339797502097796516888387824976709819247439200900208528361938392474765535970323214365302713374206937084305691504805315439797012357592932605710090164440257834693636313508772294913238623766612154533643039240863975167485052153486573856524098548134016 (-26085225521279555628687/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355537272025815731877877778518298694415792848918487553027473766272799427432536892086846898484547671846462536512868060511591337521502299096901066756491532272582604210800763228929127751116287621514231950930795394022021974552885191950643949525491840 (-52416319451959427587281/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3355144744769942512781560501070840123530019629524030671275189969023086263580255600053753813236781740049139425785237406841009034600782986420843955940254241236431873096962393787548364856990387180324020488444515871006246654012321616573047564768530696 (-209640749387390825914617/54250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357501236698680689853451101061101638074587768169120554185795927048397870757985425076536204738045198579288248066618090108495380102957243678979113114996116122180176230141031168229528002543604525369391630582965416697134233765042664565334793886802184 (-52446998144043338414223/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3332609356492221035466950927391406027779349407301194209768881131053198777861559286280715990910415561669140956749714351770575105235162479168635741703360038867155908204192260815766059464840043669951368389256162593437446435136012861293406511113453832 (-104116329718058063401221/27125000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357635196066760261059853594962561898687216689029430382483404059920100039852886940580294648683603999907707853879318286635315658635086404717074742508952966430321797910187397443608762457519103183873566969562153728406535104843211441505908206367367298 (-6556136198654011082583/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3350903965731425160113703088257042842657577271177269981610906735058757555302856786058919338443216940821956498939170184006532907070392904533729472015529901709907647387418487462500845859531064490993239396272962951732154293286054983684815739578237058 (-104687884001027317844331/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351566052680133508020353101083390767410111832766645031480028184119787777524909233397814341933865044886660284720085998033455263191351847804677129635773219685488688127264757722772340155097509419408207543232665071779908226444381564031393908869136514 (-52354285370917579831419/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3303030330984211318928614603008174710198363764760743461725391672487912347625086775292901673131574358327019954655198655942757540138021969444692780283962729364729782770713095432723706700149494194963410052473932460336972372543933576504196705812824332 (-25798058184984296216163/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313099501622624597119511340396109242769061109043003144418024667156462919875351492021887116224348331485234073879711305357645962842168793756115319479693526853847855056231226593996342508749263969409163436420080399706488729075001522078380945945747586 (-51753405252169847407749/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351102130785352008776575481641482155325141174984941271925832191351874354498283032010024446741046927095895928283723989475865986218782486515861084681822329974451318117375369615776857017424410989016190991088150689251158459345336353523335767970365710 (-104694075924560972161923/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3347920524164407395755250628890876517437978975122679149774779228001546057120241202211854989095702740165171275216287171486724315242443298421395690364443135057985050189938272011187172645935984416155941293438514824757376023893012316494395268743381262 (-104594679699543028563591/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3350174833981348000575607168618156656496185395573808680932240975321147871812617920613105240200378375829669376349548897429062704101530680153866966308542687180916256120006436851826452493491342587978474284634739748711561723076778698496494295826358400 (-4186604214935005715583/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3081469324213529301138111760137487720612761089270606246620511190957730707461369913001867757291389050264105514120019530710402681255502807749650036484850369366723825043553430295631220012707388004493213825968138707510725868525156666299183843986718993 (-416730853800227849350941/108500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3307991516050793239990247580826441933490126495888756570146951156025401753637345624507084658795697737212177895594868772008879536479814070773890441867408196318078781724213692579389992439210845875739584920855235057609961422355308419997361712126050575 (-51673615238954043256419/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3021545832025090917201562418259634445100097035750365142535024466748579771056669702163861498136930935339424414752216565821611660115638120113272604182829839367365938926879549187719955014508419875207092427865745220478829168422686388210925599253213457 (-207996566933247651858557/54250000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2566496225338393951076114082523472331810350352222116280681295830314232749278609170376180733250915542229442077493628728056790030622969745157342734587495246824027464990795716548523858280607381297577506176593843372596895597970026028976432548113342735 (-52450020632851041996171/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2683904149014061233404826561329396346217924160902030285588785530595266880390151976506575684616519802248838582274302526065680046032598882833879391762858155368054636795919534284824903187211053872580174566419671519313853032883256620998871698794430737 (-104894865770145961181689/27125000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3356774891970261840411143627333692581851617959614049836964959365090131102881979557294478469129191348079794114811298363632502365768200188066828684000490229959150032231117135084386463078924051135992565289022605481836640820677650134582612117785231630 (-20974260750669126558951/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3325824182962000606102603125827449977062944770289289685417776084273726778168612159461750384316394046702261181220705734419181435774777044010003387461873166498324765062806583545008162982154780767639365873365952175428564153060770716504736913800396929 (-51952175637394706480703/13562500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3282321770285647581107944991259621459885437987610162440111808558733735404252076650307513790655340521452732062843376256513993844806281795967630416719612474317304114704828394207451576060217907915542775939239783186021122797609853627566620795832975630 (-102545262467584695810753/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2998888570155449622987862832259643938589407909505081763076470064689971770635895282674101938144029623021348723351635057230089643419251625825675831958405244086464275859769160985961091180365624525683687229507868738712501501274295554117025118957158670 (-103665883355023277178453/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2666488467427291074760571517509690279612445333964095142078922652893468238495271480702637210741869038349797022085568785305254418755867681058654093351328403415074258161339886497200561858245284855085389758665920411271200264600572923424454899120292110 (-26195834375954631127437/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2539670542805604217646491540743306654154676316105796087156199731061221608928264486400730035477041579311610493030603802651977264630252606591746153720779041836602629597316117513733915153675646500856153824837126568380542219609780207854784067074867470 (-104743247145349283589179/27125000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3287794178474394307159975306034058421810877339798134967428437530289388394734051477838692608482590035957775724666452251053200828863459820988756909260843113637338914953057979210288131352707390223494845947015854528625169835253214660837872967011496207 (-205432462964408524243979/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2966093764452526591074090250937632282002636186037678787172656373015517433958433412481387708124663301222223286121962668889472012407014758223936532156890904222931430197833964650623130723267119894092310838707375276782559692633413333622176797757358354 (-33273268636300316419/8680000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2897326375324648787706357339504311386298420325231076651976243802273507998486200460894826062604531822637463624279044742537109601830088398074453269666512339210746649816389971201970953707558112156198602788594912941610552963968845307729508888591286545 (-10483136264364161189837/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2680290059144508990718095129738624209209638719217674533097202611350217157844435896164422620969399685391675821184168778534518707365167460342334684474725835048951920463782990560924620008005621399319210154777899279784789080908450980888829223621706001 (-20978640626617291098793/5425000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2759815924902799690315154410381507377293817088670453353345852281601644907846797138307756091598660529007864955038802809906068868058539858697758549067617718669815669040433799049352819138262727302424330654082969657784479123287417227077459928508301587 (-3248877781119747117611/847656250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2370172012239485325795747337617103538284733338281547378054104643605705710783232082728338577080910269906809658908414583076603817371659562014809465716324013112644541632214109447459568693235400024476722256562166254127151659949242208099799858894180627 (-52317001535315266190443/13562500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2222318377461121842194260727156074165451919809003004031463832303207727447718529133936163771032980786441517980615536864945847103526487088072935486238986296793466932240164509797916523593307370753367025421765973723173544383093075396364406175721791616 (-26193974428335405780539/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2030906928183363049096803897816287179543624414584118556745967603492175828682620654959242596870776305791118581492493607040516942647053064470274258741822735577543529802112012144887184072934349348468655176706506499539336152607884301148149983834620177 (-51809058267568770043203/13562500000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤279) (j : Fin n) :
    Fin 279 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough279 : ∀ j : Fin 23,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h279 : j.val<279
  · let offset : Fin 23 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough279 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 279 21 4 :=
  .split 1 true
  (.split 2 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357790409730844042904261633281843277190522815737252647543217642685121680120317758752814404847609703798875766112490193113080663683275969797767294098781231772302468052923253226081803050266077951917744515833079550876901781909027540293673482178609408 (-4196121157516844864739/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357353316175383195932287381565896725730340571013983250257342868772977861170592087407611578410924543495237520068013234278159301604075165031278823220904664646071129865862795648747121825256199190231120755427648884624841767840884402109078888952185088 (-104889374514381712414917/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350314054829565765855615949924914851960168883472566603584858041263663621446074898146719755695014524965847784428086252696706922972180084721466767777743321324612845160611411431077860050728791653016052801016043545506792574454726563631180323431465216 (-26167364242270042596543/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3341175358720784994696654858832841972702584289854224536731843547204338971927657531762096885106191383364689374239256783105473575030676571042159923196404155241148269625248281021377851751172138819332259588995966463936866923476812495221157582953472130 (-1043839469790965262381/271250000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 279 21 4 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3356234808848129913493837465101074188836210421461299976712255915366539047821706406627964666165807078521863531712088851738352554329517969100652847369136067100322159126967496791607576894677233064250658779394211233033944689285755731336539461777948800 (-2097088599007681060371/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355140603307853094305497514636412960878691329155955715646738904051694256459836430747786297247371434954286915928721525291251394836480354501500898500374571503714612930962643683137333369877224687840390588985258358683176981940564498177617948124315776 (-104820245120398646750067/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3339797502097796516888387824976709819247439200900208528361938392474765535970323214365302713374206937084305691504805315439797012357592932605710090164440257834693636313508772294913238623766612154533643039240863975167485052153486573856524098548134016 (-26085225521279555628687/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355537272025815731877877778518298694415792848918487553027473766272799427432536892086846898484547671846462536512868060511591337521502299096901066756491532272582604210800763228929127751116287621514231950930795394022021974552885191950643949525491840 (-52416319451959427587281/13562500000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 279 21 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 279 21 4 :=
  .leaf (decodeClippedLeaf 16 3355144744769942512781560501070840123530019629524030671275189969023086263580255600053753813236781740049139425785237406841009034600782986420843955940254241236431873096962393787548364856990387180324020488444515871006246654012321616573047564768530696 (-209640749387390825914617/54250000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 279 21 4 :=
  .split 2 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 279 21 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3357501236698680689853451101061101638074587768169120554185795927048397870757985425076536204738045198579288248066618090108495380102957243678979113114996116122180176230141031168229528002543604525369391630582965416697134233765042664565334793886802184 (-52446998144043338414223/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3332609356492221035466950927391406027779349407301194209768881131053198777861559286280715990910415561669140956749714351770575105235162479168635741703360038867155908204192260815766059464840043669951368389256162593437446435136012861293406511113453832 (-104116329718058063401221/27125000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 279 21 4 :=
  .split 1 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 279 21 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357635196066760261059853594962561898687216689029430382483404059920100039852886940580294648683603999907707853879318286635315658635086404717074742508952966430321797910187397443608762457519103183873566969562153728406535104843211441505908206367367298 (-6556136198654011082583/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3350903965731425160113703088257042842657577271177269981610906735058757555302856786058919338443216940821956498939170184006532907070392904533729472015529901709907647387418487462500845859531064490993239396272962951732154293286054983684815739578237058 (-104687884001027317844331/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351566052680133508020353101083390767410111832766645031480028184119787777524909233397814341933865044886660284720085998033455263191351847804677129635773219685488688127264757722772340155097509419408207543232665071779908226444381564031393908869136514 (-52354285370917579831419/13562500000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 279 21 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 279 21 4 :=
  .leaf (decodeClippedLeaf 16 3303030330984211318928614603008174710198363764760743461725391672487912347625086775292901673131574358327019954655198655942757540138021969444692780283962729364729782770713095432723706700149494194963410052473932460336972372543933576504196705812824332 (-25798058184984296216163/6781250000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 279 21 4 :=
  .split 2 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 279 21 4 :=
  .leaf (decodeClippedLeaf 16 3313099501622624597119511340396109242769061109043003144418024667156462919875351492021887116224348331485234073879711305357645962842168793756115319479693526853847855056231226593996342508749263969409163436420080399706488729075001522078380945945747586 (-51753405252169847407749/13562500000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 279 21 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 279 21 4 :=
  .leaf (decodeClippedLeaf 16 3351102130785352008776575481641482155325141174984941271925832191351874354498283032010024446741046927095895928283723989475865986218782486515861084681822329974451318117375369615776857017424410989016190991088150689251158459345336353523335767970365710 (-104694075924560972161923/27125000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 279 21 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 279 21 4 :=
  .leaf (decodeClippedLeaf 16 3347920524164407395755250628890876517437978975122679149774779228001546057120241202211854989095702740165171275216287171486724315242443298421395690364443135057985050189938272011187172645935984416155941293438514824757376023893012316494395268743381262 (-104594679699543028563591/27125000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 279 21 4 :=
  .split 1 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 279 21 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3350174833981348000575607168618156656496185395573808680932240975321147871812617920613105240200378375829669376349548897429062704101530680153866966308542687180916256120006436851826452493491342587978474284634739748711561723076778698496494295826358400 (-4186604214935005715583/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3081469324213529301138111760137487720612761089270606246620511190957730707461369913001867757291389050264105514120019530710402681255502807749650036484850369366723825043553430295631220012707388004493213825968138707510725868525156666299183843986718993 (-416730853800227849350941/108500000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 279 21 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3307991516050793239990247580826441933490126495888756570146951156025401753637345624507084658795697737212177895594868772008879536479814070773890441867408196318078781724213692579389992439210845875739584920855235057609961422355308419997361712126050575 (-51673615238954043256419/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3021545832025090917201562418259634445100097035750365142535024466748579771056669702163861498136930935339424414752216565821611660115638120113272604182829839367365938926879549187719955014508419875207092427865745220478829168422686388210925599253213457 (-207996566933247651858557/54250000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2566496225338393951076114082523472331810350352222116280681295830314232749278609170376180733250915542229442077493628728056790030622969745157342734587495246824027464990795716548523858280607381297577506176593843372596895597970026028976432548113342735 (-52450020632851041996171/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2683904149014061233404826561329396346217924160902030285588785530595266880390151976506575684616519802248838582274302526065680046032598882833879391762858155368054636795919534284824903187211053872580174566419671519313853032883256620998871698794430737 (-104894865770145961181689/27125000000000000000000:ℚ) true)))

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 279 21 4 :=
  .split 1 false packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 279 21 4 :=
  .split 0 false packedTree16 packedTree19

private theorem packedTree20OK : packedTree20.check model ((tailRatioRanges (1:ℚ)).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 279 21 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3356774891970261840411143627333692581851617959614049836964959365090131102881979557294478469129191348079794114811298363632502365768200188066828684000490229959150032231117135084386463078924051135992565289022605481836640820677650134582612117785231630 (-20974260750669126558951/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3325824182962000606102603125827449977062944770289289685417776084273726778168612159461750384316394046702261181220705734419181435774777044010003387461873166498324765062806583545008162982154780767639365873365952175428564153060770716504736913800396929 (-51952175637394706480703/13562500000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 279 21 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3282321770285647581107944991259621459885437987610162440111808558733735404252076650307513790655340521452732062843376256513993844806281795967630416719612474317304114704828394207451576060217907915542775939239783186021122797609853627566620795832975630 (-102545262467584695810753/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2998888570155449622987862832259643938589407909505081763076470064689971770635895282674101938144029623021348723351635057230089643419251625825675831958405244086464275859769160985961091180365624525683687229507868738712501501274295554117025118957158670 (-103665883355023277178453/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2666488467427291074760571517509690279612445333964095142078922652893468238495271480702637210741869038349797022085568785305254418755867681058654093351328403415074258161339886497200561858245284855085389758665920411271200264600572923424454899120292110 (-26195834375954631127437/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2539670542805604217646491540743306654154676316105796087156199731061221608928264486400730035477041579311610493030603802651977264630252606591746153720779041836602629597316117513733915153675646500856153824837126568380542219609780207854784067074867470 (-104743247145349283589179/27125000000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 279 21 4 :=
  .split 1 false packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 279 21 4 :=
  .split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3287794178474394307159975306034058421810877339798134967428437530289388394734051477838692608482590035957775724666452251053200828863459820988756909260843113637338914953057979210288131352707390223494845947015854528625169835253214660837872967011496207 (-205432462964408524243979/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2966093764452526591074090250937632282002636186037678787172656373015517433958433412481387708124663301222223286121962668889472012407014758223936532156890904222931430197833964650623130723267119894092310838707375276782559692633413333622176797757358354 (-33273268636300316419/8680000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2897326375324648787706357339504311386298420325231076651976243802273507998486200460894826062604531822637463624279044742537109601830088398074453269666512339210746649816389971201970953707558112156198602788594912941610552963968845307729508888591286545 (-10483136264364161189837/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2680290059144508990718095129738624209209638719217674533097202611350217157844435896164422620969399685391675821184168778534518707365167460342334684474725835048951920463782990560924620008005621399319210154777899279784789080908450980888829223621706001 (-20978640626617291098793/5425000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 279 21 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2759815924902799690315154410381507377293817088670453353345852281601644907846797138307756091598660529007864955038802809906068868058539858697758549067617718669815669040433799049352819138262727302424330654082969657784479123287417227077459928508301587 (-3248877781119747117611/847656250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2370172012239485325795747337617103538284733338281547378054104643605705710783232082728338577080910269906809658908414583076603817371659562014809465716324013112644541632214109447459568693235400024476722256562166254127151659949242208099799858894180627 (-52317001535315266190443/13562500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2222318377461121842194260727156074165451919809003004031463832303207727447718529133936163771032980786441517980615536864945847103526487088072935486238986296793466932240164509797916523593307370753367025421765973723173544383093075396364406175721791616 (-26193974428335405780539/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2030906928183363049096803897816287179543624414584118556745967603492175828682620654959242596870776305791118581492493607040516942647053064470274258741822735577543529802112012144887184072934349348468655176706506499539336152607884301148149983834620177 (-51809058267568770043203/13562500000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 279 21 4 :=
  .split 1 false packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 279 21 4 :=
  .split 0 false packedTree23 packedTree26

private theorem packedTree27OK : packedTree27.check model ((tailRatioRanges (1:ℚ)).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 279 21 4 :=
  .split 2 false packedTree20 packedTree27

private theorem packedTree28OK : packedTree28.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree27OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree28 from rfl]
  exact packedTree28OK

private theorem numeric310Positive1TailsG0S2Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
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




private theorem physical310Positive1TailsG0S2Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive1TailsG0S2Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 0 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive1TailsG0S2Grouped4Support16 p K hL hU X ordered failure cut hEscape

#print axioms solution
