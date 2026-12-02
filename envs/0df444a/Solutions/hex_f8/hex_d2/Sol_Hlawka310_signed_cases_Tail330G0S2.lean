-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:36:50.586919+00:00
-- url     : https://prove2.me/submissions/ff17e577-a297-4489-8638-1880bd6c2c13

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

@[simp] private theorem dot_row (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (rowForm i) (chartPoint p X)=lpNorm p (X i) := by
  rw [rowForm,dot_unit]
  fin_cases i <;> rfl

@[simp] private theorem dot_pairNorm (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (pairNormForm i) (chartPoint p X)=lpNorm p (pair X i) := by
  rw [pairNormForm,dot_unit]
  fin_cases i <;> rfl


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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private def weakerSmallRow310Rule (r : ℚ) (i : Fin 3) : Row 16 :=
  asRow ((fun j => r*pairNormForm i j)-rowForm i)

private theorem weakerSmallRow310Rule.sound {p : ℝ} {X : Matrix3} (r : ℚ) (i : Fin 3)
    (hr : r≤19/500)
    (cut : (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound) :
    (weakerSmallRow310Rule r i).eval (chartPoint p X)≤(weakerSmallRow310Rule r i).bound := by
  simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] at cut
  simp only [weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero]
  have cast : (r:ℝ)≤((19/500:ℚ):ℝ) := by exact_mod_cast hr
  have scale : (r:ℝ)≤19/500 := by simpa [Rat.cast_div,Rat.cast_ofNat] using cast
  have H := mul_le_mul_of_nonneg_right scale (lpNorm_nonneg p (pair X i))
  exact sub_nonpos.mpr (H.trans (sub_nonpos.mp cut))


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP49807D16000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115312088065, 10115312088068), (10231048012982, 10231048012985), (10347206054313, 10347206054316),
  (10463784511708, 10463784511711), (10580781704519, 10580781704522), (10698195971425, 10698195971428), (10816025670070, 10816025670073),
  (10934269176702, 10934269176705), (11052924885829, 11052924885832), (11171991209885, 11171991209888), (11291466578895, 11291466578898),
  (11411349440160, 11411349440163), (11531638257942, 11531638257945), (11652331513159, 11652331513162), (11773427703092, 11773427703095),
  (11894925341089, 11894925341092), (12016822956290, 12016822956293), (12139119093345, 12139119093348), (12261812312147, 12261812312150),
  (12384901187574, 12384901187577), (12508384309225, 12508384309228), (12632260281177, 12632260281180), (12756527721735, 12756527721738),
  (12881185263199, 12881185263202), (13006231551626, 13006231551629), (13131665246607, 13131665246610), (13257485021039, 13257485021042),
  (13383689560913, 13383689560916), (13510277565101, 13510277565104), (13637247745145, 13637247745148), (13764598825057, 13764598825060),
  (13892329541118, 13892329541121), (14020438641688, 14020438641691), (14148924887011, 14148924887014), (14277787049035, 14277787049038),
  (14407023911226, 14407023911229), (14536634268391, 14536634268394), (14666616926506, 14666616926509), (14796970702543, 14796970702546),
  (14927694424306, 14927694424309), (15058786930267, 15058786930270), (15190247069405, 15190247069408), (15322073701052, 15322073701055),
  (15454265694736, 15454265694739), (15586821930036, 15586821930039), (15719741296431, 15719741296434), (15853022693158, 15853022693161),
  (15986665029070, 15986665029073), (16120667222499, 16120667222502), (16255028201118, 16255028201121), (16389746901812, 16389746901815),
  (16524822270543, 16524822270546), (16660253262228, 16660253262231), (16796038840610, 16796038840613), (16932177978134, 16932177978137),
  (17068669655831, 17068669655834), (17205512863198, 17205512863201), (17342706598082, 17342706598085), (17480249866564, 17480249866567),
  (17618141682854, 17618141682857), (17756381069174, 17756381069177), (17894967055658, 17894967055661), (18033898680239, 18033898680242),
  (18173174988554, 18173174988557), (18312795033835, 18312795033838), (18452757876815, 18452757876818), (18593062585625, 18593062585628),
  (18733708235705, 18733708235708), (18874693909701, 18874693909704), (19016018697382, 19016018697385), (19157681695539, 19157681695542),
  (19299682007904, 19299682007907), (19442018745059, 19442018745062), (19584691024348, 19584691024351), (19727697969794, 19727697969797),
  (19871038712019, 19871038712022), (20014712388155, 20014712388158), (20158718141770, 20158718141773), (20303055122786, 20303055122789),
  (20447722487402, 20447722487405), (20592719398018, 20592719398021), (20738045023160, 20738045023163), (20883698537404, 20883698537407),
  (21029679121306, 21029679121309), (21175985961332, 21175985961335), (21322618249783, 21322618249786), (21469575184729, 21469575184732),
  (21616855969944, 21616855969947), (21764459814831, 21764459814834), (21912385934367, 21912385934370), (22060633549028, 22060633549031),
  (22209201884733, 22209201884736), (22358090172779, 22358090172782), (22507297649776, 22507297649779), (22656823557594, 22656823557597),
  (22806667143296, 22806667143299), (22956827659082, 22956827659085), (23107304362234, 23107304362237), (23258096515054, 23258096515057),
  (23409203384813, 23409203384816), (23560624243693, 23560624243696), (23712358368732, 23712358368735), (23864405041773, 23864405041776),
  (24016763549410, 24016763549413), (24169433182939, 24169433182942), (24322413238300, 24322413238303), (24475703016034, 24475703016037),
  (24629301821232, 24629301821235), (24783208963483, 24783208963486), (24937423756827, 24937423756830), (25091945519713, 25091945519716),
  (25246773574943, 25246773574946), (25401907249635, 25401907249638), (25557345875172, 25557345875175), (25713088787160, 25713088787163),
  (25869135325383, 25869135325386), (26025484833760, 26025484833763), (26182136660303, 26182136660306), (26339090157074, 26339090157077),
  (26496344680144, 26496344680147), (26653899589552, 26653899589555), (26811754249263, 26811754249266), (26969908027132, 26969908027135),
  (27128360294862, 27128360294865), (27287110427966, 27287110427969), (27446157805729, 27446157805732), (27605501811171, 27605501811174),
  (27765141831009, 27765141831012)
]

private def supportGrid310SharedP49807D16000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP49807D16000N128[i.val]!⟩

private theorem supportGridValid310SharedP49807D16000N128 : supportGrid310SharedP49807D16000N128.Valid (49807/33807:ℚ) (49807/33807:ℚ) := by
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

private def supportWords : Array ℕ := #[819770859468525392346704683765298813129727870954457689681711694450974132793229814891004994733125474664891420470973569587202258218351847168893516241568401481215448960533784801290614388133049987653520231650344932577263967071396019726099018159041944989615998559280343083087740188643223791883498035832499516082471153975538011842449013759651175488866800551656123694431733474012061215584985443475526434083743535001172588,
  1046025575096694573226093457984840069833794483613429242305940563776452692669053686048437974228942047859366389649382815676245281295481217075914126072301911759899454870976474542380257730763877749735504775152612150385374499459005539870538986100494749000729557896821669962221596526047719949579042448015745104486913279872724879366303262645679530140142557773917546662045599239489207413770466033954976682790348208364242010,
  773487534938013625528754586905186741016991545220042447879669569466531644696058928022472654162277885496575310480717349988814551413477728954787501763087398839776965260528843928727698441199145390063413638840500442641331988121258659349823675408812773193511380783800867992729989046085997413494688059503833012758309422531397557927140008531940602144660824951162417551183567445808298291866117498354707205988870407936292569,
  1056483935989149566273952938546482888366995314547806225936439651537505326123153079674049216017273103199190125075693308348572629733941521716194254120723389108231377185524438179602570827648648575460347501952652557673850337722290120706531109687720345068540667676864631484474078708764444695730381684984912891527158153592155029757400249671632994792031033961539248952842403919105496889917536962880100057264133347933994485,
  938435569734016193974866454266187558881820857475901373327036745656157151860776313269850578191068315924721331296010654535025012973349108809584206283593439150957217142748927485094172716831205994246685032564522538781749468293815294229991918264346761653477996066007204753555998209042871393265105316113550181841591462533092430421816715504492656141611267242780589253144279886998222373965743393466128239423191198211235197,
  1042282134076646885653696029511224406188839617293741288558884830249540492628275434136413520996332082257101925009077152145103161992506317549928651301541149905919983811898548985621916843326570305482443694368356683296376385660529018368086675199026440882484762325186133104921754103480782884007629382458443121181119525450116670579587084795620771274155133119448586855051172930807333006485459303313322122087489294090515318,
  772686590840775161228843129600929523355051780040512965715593588257610508380937417575074437524742889344571911205719310098539842691944339889528620364378305627409026959863960219218044467998496389299800092639227893755807758059104087427679825181099504901199729225510228082234340543271822120829261223460585558427138034418557149249688960585781623878434049599669451004955990609467374469259028994187697144667922354490456231,
  948906537768447594251381905384445608553929593820080280844154509140226130082739874021031137309016438972488693701252644209978537458804608890041777540081538104005873167802043409972009605021974949589772997353813620779245197223073303505106455762553600989392071142865338957265142739323049927937357919083931923092085753112967419884239450326596493035000589208582539322116855271332115995165378425646331904834916823672836124,
  525943311516702171458392306510056768818334196942490416484892718180629319114679909910045586846973769655012488868790518948414125858495775170434425511813069038467641818890440267564617089445213711594545130019268586339344383243998758622199624257470040749396784219634160107135405643250192923576319072704953085491826985719546471245133024560375673512143107800260042128637978623460299864506210510097878542113291359060232819,
  522112739568101808282807296276319726272607476705445620404001800099171529142020312001490853864803600512051869814557057600440310469133050811582749733429322895500807193326353464546473946576692258378000717135689806948027544297414037145347022258734926743855788810469564578786138688836099916688349223795258748053995523871764608235209268419162725319805410262598340407710334555605109825634563546267102502354932280051538323,
  353390341081332490051799211392597647896457771773781394541654956005810382569432098827002174772426904558026684580718251154857762901089465398946722608311302298224179898116357516705759546119664002844270895353252532642855098906868191802996682842572897630587782869363419459220867442585225891420777625190612841194344385301177731092164360331493204744229488239364074812952086085492025462065199013576020374100731468331699952,
  365834887117345120276047157224379477577923675525381467911309994080298748671238266613271373169406059932411165614737415795830177051403123527681927731620714424885622859496397320855850248487188836234939877462331698104241527239176384281198011761417815758877205405544970503596726574766278148359135310529700815444765239776138781658746898371605788787501524576911040064436663959674242788417037556495718360963072820573316211,
  847666498607979407253350816871835901547449851703435834395709963286940040902475188297977911433405548800508454356740808830398460262771217645361687991133846303229094888975684132378928925838293979090257246527460284016951510959252778688224499492053405775244272924915077544818270913033650019804145429382462568774806778405933084610227783060953566603660819134522340330997736395180241014515264157372368173282233597008298103,
  772266118115616921891083885402237810233989257744872701136929281555327841706393665098896412607223888873655431136152979578959523274977305937106851837516590129446993488109629742092371461435271306708694660756694135728373189729830927879256552323685963852060496183682790817034548646076132170117850213607549876706662707827792330609680542979653254409288387055229494418808746959409929516768593498358738978719014304712896440,
  706092350405125092002670339581663268910005981281675474425438689197718003104472729776497960302771839589258815061782613328379102684631898329529508293392102544326161060072675343281522756059681019898364519928433254187671208589417487658488661766702864981503273448256216617928854574910042895709143004191676471160708034420763148688076976950876118645951242342249257456362637090021802614695601914931096831936446289979904194,
  738399761386646706590893153386507139680806629781251561343722932042686676511579590276813941625440927543804506606022654370999779727674305291227154083440730177391655459327039547867991847994746232856703788197505042812589333941319413194068169472461066007269059339746963623447065364324164456377927254970378670573070172092999120842252532585119288467638158352885642719811677213208650369589142765742008891208665420479873107,
  714539349980967547525152994808629316782851630534821186079987107853148470291259007031970359625082889666922756139425388691947929955045036375504945093173314247434733018871916941111671874682881107366495261199004532122657551826828944686566073200695714837023094053192132082458366245638591196178887529576779851730584248996621802828997032208467748021226926527751689733336325519867379102010968071388885029121645184647936092,
  538598201212406664495661191461664175772283737775075642462541140016353982019696697627389097051580786624215720036625526073967153214956174053180938569926727007726916815578063189864134031971344961853207054872791135513865713414011369271437487762675824387172183344288231473044824486455948187599437473175943281057665887028817095389738742694258372544374346062818303579173454930321406424666808127748746549698402410920587420,
  584729394168648313520829922642761096168814262534609061051933053103664057708127340612258281906670853109544217465421596752434291576136862709520813876825208332903233216350026704135985941733047225558959961169324702936070736061916399755374809845618308283714099319098996884547795262768481632698490410699007147217578386122413943478863516108331708033804949668905043415784936944403512722247806600903912478154619519880991321,
  1181020986429908271205788795193993787183394179446648719048332469492723955592841545827958030608443050337701147306987015652962347486922824992812074252009746554108784126125700932766393828783641177038125394166228879872117832316437056091838347145514998767087837889556366449686834603868196484268326790286589535372686125322011852866296943830249330123014485345526912428547589283959703126376043364250498240663503266089085525,
  1171557324764356574508020289134137723102265223289068877429091263711168349418131187480305619905905010241897865372966102158531899160458340036911795295053410176041159037120122113434146900795538626301481524535780762004535280275047768368521127083784474466589432868121207928278253617472138461972863977235196946708542800106612576878363710803951868760480522053739846591159135825127926400810769348430049326117396250417296885,
  766791433787634069703674465695049660574140537159373967427945048492958372668403464548406741846167743015293677746077155530413295794553239997541918007969755366209733689190965059430124564759378535847207533878311498592384865713616951039920542474058856499218434617781622035924421577937554570603942877489338357098900165964656966882905646604800735241327416241907428808427259140712977954778162073490426021157736631969546996,
  1112940355332734545268804555630620150457289437258219663872448602952194812267919376049608560416208139348040459326059585303571106679271065166576970160146340316523166793649283257643980842228889844516327193090895625891669713834665892157093104029067636352292625939348839320442781402390593333146929270998758978510913190364261057483449139348566206777823430489283094101201938479881028237211727771519248112337736990463649651,
  769427321380901486015762515439348946878547516105303863482479581611124293667888147319819639557488454127175527674772763746268205023609208324506161994933897993827855185437250430649980044594430014887420064173385629789869062091277326533660405467360331720117695751989970915493802723810894387229617542350838650676105679664819054018758064063691309783400145552371242353644849510445761234185426645141998579213471360992877696,
  645433619237839381493104029938840313033634338294928268447227684152740367691975069799096304931149452895761652665231700477546788378395862766629611624869246461566577601904286894935620361707854290143623468419153999892805231821995221185239830088889587815552203457848538459837022251637226024433116948911801330162282105284398536217496617968513073529798756531135389847398553109295487977449140212020502415003608074255517753,
  430639960987320130246181278087620526150734082427368430598651493046802379166734215853238680966700875598212684442000436498437549157348703915522198947554948074894225362489785551410378355348551789957174811274704241176305449782956155644330304357439653192141241213162362903946529994179010290156321823307044703182841286857419365869379314427652872734574679351969184414027949253023065678732901530288515136424487126599268094,
  631526981899092568998244513228359331049626703777599083329684469894400330098270959375906079260739650804326761383253294010850504892994404371328482224472329187125443128070482619974659792429294898559912581097606369643973218247143611828879174035790562781852785013090331812993921439831816229601684949733544297003728673923256394331688496488270439455374445617750407201775118148350976825756025784798302841364521741701338158,
  851913715280497409091710571146419666759670836405237509877681782190921617159647581683762593466548307699694713269141366912613813082897530161347551209852366513501657241531558148174058761388717252783800014741166321771628636165416205569647769499781757818403102281279892671966999588536883824712452604328503806663471902388048952134477637047676073440164904799772722835733195582754294998046728997296080668102012766206283520,
  642140423295650383509493857219835365004878728820081426779301245908263425906051878291067425975492406446928644276944281497208110308316832438122382101053002666166688435702805632361492659274741712351943247365920984297102150711032858052738509353414273098227769399891836506113746898536694773497583961107073549464510580391453614372213746276886633995260697973278858137136404711752173269725055669733512601251920742568629311,
  561452775273036412099814311758484035664605913072268773260040863704202557923513443613952315522440803560912734668437073062159718070063302875194810045945396435486504548510396955096284821687852153607424217187257415597416442183772595527650345721345461889373026419530255415507775462277703421765787374795770194546866681087064146871758881135380770559633823640216494001969062502303146181723953240019690865650986870495247519,
  1051908114153726899368418387476510154860966440355690787685276998406458363120636186741426435307481830182123885096349607936192272501123688197755421213985053931599748369630210863969289948325123904025807100255418856819469762303913682660038126634938296530002287142930227293080847406841220999836569709901934837666528597416166130252072421561318407452162777179390593762327047651189110664507463089342851146899514080706431065,
  1107452289024737772496394645555526716621504138981886704457924830512996460318571894548952262943718703092991082046660341497845089943951971412584520018080588426160731755212864635060411305439123873932417213404041329442198454580913920806113303596524309299918668653470913693900001311916381676484420158866131448446166533096233397140608701299973672672834032014058333605021157336212834864766374625512187137581073758976454195,
  527423084723909168468813060927363652043466861851444779361944031543275548141368317542311239721433522922713869325600199574076548449425218108825134936452914388970614065907909619721430819311722058053711337375870017598169318537597028147802257729564192560748896914038282104279177301523818429841313594844883968891220447036641643516631299634564010506924094636352214882990167647295522272794383522858742694305479043921180801,
  951879821958373680752564338585812947357640977028808392204035431756123335108176699908449188770813277935393657941671372955251239905164576415683782163825250999991164599807392533777817579169374158730371600460297199547586188339347894679939141537455969844454079951621963491707239410669803521265738669687409124410478286031096437733819332143120221693133947234519960989318558409279645346173977807676568527520524096384902843,
  684610532035181142036581811313424734006151115798711831838663570641450671281394076058690914785287277651493087450644491241741700612840702002825628023919507501868443504380155953547921154376779721419233337235744853236745766023061893030799310095396434057617969886941193601343815203318216110995546584763717990308279203937335511116291875712418735040539566994616596233178967925876169815025665673157391388693276756889687263,
  847742926866768837752825681629065368050906572203980724895321556852840288938288925124209610087872799519134834366396752138939570235585263284915168575702385575104497650121976592140385895277707154287583568307616049328553055233931420064428952814655279750383963392182796562145728075137915954626154299687148589177247148610844411228367932465051526119985949873751627988469670145813838187756008870671875360528130642087408808,
  985025855144180281588174767269136928683581769390323804086298118337986610121462935549026246599213749085052353315245300644160870782272063637762003676605257750274360935107828057692576465726072783137774470151787209799143397963104888616595361601902924673545124566835683589164450538470561208651850468029327308855507629311693378921533737294809831276643991717655635410166045341932146739843221388058426911296652102287901465,
  500716374372593924701326024955471443675629391630302276243753339158296018467121694654656524263708303027843751654832502655042697128425623394639867662372971932775837519529501138971294720003152858203022900747918494179965568322377313820238572401430876519052735180338158401465067481997873994255769149183613468326244228378532632418608945972715409009879047023345382657818921144480723372809610708155349070742393703244905253,
  729312870777480378592576255197215731264266597719280462567445454994613268298217278907039593437209336978824372791474311931165010149360467444927126955233458263628355860584629936824754744474698119424902261512908364674661630729015545487706847406114324716523960251177412595804173890658232654811177505966335408385033306523663150810214451607595456853498162898041412437897028994446016471646515912967626984931791141076214332,
  356389423027954781294279529691711349664955043125033509530696936967633636944347908430412444318674974996181680995439086298477260373378611589200481977759371622865311753512524829770206375961969988236661815066004113522976618776253677511793938633650090846568409701505336980362645120884776511500802046413342946856713241257862727826534636722212087696915542229094618309373068802895921236161895349556223030271537430196420045,
  1038838404105722168472572620344439712415660591161545021377922009566140067809169707636688203363279897604858237542250602199945170064182051082070981277230505647227919524352352745337703332131995575085843953558985670041069942249791505949928943330955173566884675518170972524384873285674278442056427513546056228979984684127157291381645367302985497301083470693509417550514690230470809347235254064134468265068313667199393929,
  1060704735975736021712847328662839610960451946716814657210593756249988717216305269525602946352138802974402952782643159728671362717979340718330948325542131814871543269619372775873378721577967024894176351628880786718317934295010164370763318391525908837454630715685458716156923444554777127509853723510372305224954755259745711695678359343871368502205844032299819965482324128396667622372657188620194453332803448715191430,
  829684933169719953457020899922991858038816132337748460598839258042041835525682985558274208526860357390516551027974558195370371944530083765015314018183864117016334609762081682647153757428520500990166303338989198934653489476955718109572869970131468968734026855064754256694419266707649679767359327940989777453959759618697126923096345241266589503736069196081185786339597480525823049816295922033213676974419653329170493,
  374777220001392330023662788880853824293754320617544851189859509553482083420012632909192986015772662153368484836653574521315638408289549015364649902623304915116651237590138575480184256957924846587328897569787649552606499217160097589629572925345806683339942080508513325259996456000442357975012282549578592507969312249736269433861254480951265428520093282075940914570800892743021740681453435262735366773726411468368282,
  663720321610022430056981384240064242001260257273422024696595252762421296193755042544846732126072597686638931880091911921821665442684634505452763047785364167635108251523765081072371215189117751840272437418853888927640177640406267181059752182778479220132480434875152680092838343234397492942621389475096091211477241258320099779887870751980754126569545497864130784870410682288861816313653579130570686428595209177500494,
  548680545910946493295472924162751829052707856568091419007507922587273960704073814877617871230916219815812780704170009935013982166982866145416503133138015715465328990202085215144519303356372263953743627178072435220582640136401919768466718087413254016575500053907034565649993139033190364282045424236580298287042015469470248673967215299121168422488591850308396152922573901145986634463822778450612967636508944896643919,
  599304645164548957008763781545918292725430320843962629245998637037351082919339241543685990414415342316256856325042596768373408578224623420811936268177265393999170536055332886882531927299431433620044028586540001825983958949967316670978322171642843457908223046185487988038679931851777425149759504250709686700103412999995520134394264284102810357293958373931237951326706519268546241534888116419830621429952589370076366,
  927736785452304163878688346570202080496145125725019084036078712789622697228294484995591217921263746789343365206655505118373064721005861928230054709697111130594744429005989021492599920900236138054753305711828066014700599207413434761410083970362199133026323736648903964348012806547858940233647505593594771115735894882630719406640532225794398501548709571321550779545883871722702956570834121271907064086650272432241575,
  568722346709597356796315181185659741189274067032998436030970962338414183472999993016757051764722061315884621149635760444386801185800963826734947571996947412469518968000081164999135731367965949298585143126270632695217034686659330246158962082584305617409511060311555315576888679314234812695851097004439831332514757442217180996423119641939289530150777775865898111748689263921752976922038505586659874655330602973638414,
  1085947886274095426753064519117163319748146549068846910437647032163969263355135873745855546908704714504954551934027337613412135368331846003499443317171774822164252065342363172693031860344227814612256825832497694066739440795549933192905339335759701240097627735812814821412273624815682314447869940150345427016884745709988567150832242911440373885123218541283783167483683709682920508060331697209698516260559571174024827,
  773081696525658916479492195541010139312874839347060952414430785400255286769937234413093465092527217445372316455234447921564584418663631214261657520995986355947957419228261828642737025959443342292375053354038742942279896854755207084189916855747460438536249751177938015183331932798688640340599413080812024356330254079516202369289063526304542589108731431775278435652170796967066497629511286769804574397073745544994728,
  811841497747553037679589193485206921892064873867042606523990342738819030003932153488154201941314929377843196470014821558231361941926804812366745247955333004930672304502027394902066068044043852828759537619891656274045893837324804571491614388672296331903752215166663507144419241965542765256139720482175009604238078341935225136602433572487855529254287904325558168059071392437909613684970553286324890959616865356393815,
  663602017406592146922054698403254639895806832977139189201839803301237368286582296534589020745569359272257456129748003262862101997527899240687964042960336948199413825844286858921663456822497657197304183271027476811078802029715323933162230443901015009728820642845292922758643792216292103430311012216404480170966654465677504056839299314601354225233771024830651146069252109417665861460526025562086648851532180898429094,
  1073645113919386180265556155964104576267858538614139302072204872757565309778737561214430061269384757424226483740669483167910009832698972101344729255049494701993022894664914089868495941158066811598048204621282200580712247654912930062159090099405792239098612100798169279006573032282879411581513504119234144745359429658768730132987917511691444825943380398595039469257064573666270060515304977355860156147257510026978011,
  498360488761594420769854824346699653660576334149777396401959301506147260271706150194650051754793106831358575664780350231438663749507014434787200397450098430729720752415111210167160837495927718266694150445793497749584764972083787953770827994310345497768295286165391056853679906716342011058988460065465399744912655933603012613400186463986601394588329315699920496707215111208330566465223997656413692178077940054355046,
  1007463518505446865441716727366540633235062475013896973224723849028216267315422195664501984395024384347488690933791091200201065918007840335047592672685641915836201054388367148040842669865226735699493317850489543486123772928066991625791471799238048200745217913567571108498840420211724271652585608661335197135556190594871016404168034497162601561362413951046921957403335733118968055599558438371361502027973165800698265,
  710522044316973538453367671994913652445625791809427479130403166050791057651613840189166081684455778710300246418580736251111923487298025587211248972324416888324712120259175530383017716720263021858941381233569537624367745823272692314891895792078224215743475828487556996524628247922078210618897564229080469874630595706543887228092636131557527313647325567977501365244417407427531545349267618284309124705986692089332871,
  1043371509225076984172725410162820879679424911142961941352877397926974633813776251986241087627685683095575023440703955644395995158089179325595698676513891902084366853106267167743078667405549777391366726634465043615277225409272300514751219205275745813688118354007628661189830657366574844806224632932763212164392168808100405551755442032580050991443773707427934735714996331233879599335710847480772961900295907566511984,
  817453759307405644691581806353208983536830925123665555753068082112123218744838396308132073291506474141554214827370258120460109731375155672712705621634446488114347956826898144706857163560022063553396117936051522534918204571649678614771160124469679826009369810740809510761088153003140478537206631861991649816516620744947443378144865868393911532571953543808114160177061999140373354350408906750494852650660372797319640,
  347646307426603028635446781460620978301247364036258002476372429590406908516067772812237254889297830593391800952357659690297434281564911728981583746298568013240032949273006432071338384684364263062119144876298941655928215810575787936220203007551835424074748425587188295468016959612902334537026471276674896324670504857602281693747378842723095754513951755121680364942935539887280665228313512415816852620221600194182916,
  1071427757913080777116099968622041700415411595235277248641849596039171509814809803819983371592997307752537275669559392061919929656415654345492648445565723297427442343905319712483524003947919232363976557388549977669805677694855720665306450882016591021649117621413738295261174421141293057004525792638675456607684912955755015121158496546129982207060012624709001829580014648983118121928809344860564003992290769700878330,
  29793540008476043390126986524568888755184005926123503360666369622304617022626207118536557755930274458650362985954808992466453723425400097765667809449416517631581369380212468546084155783912086256875094305140954760458590192693909902953506066222748772036045885774088508428286086227405059455559967284586241747797581]

private def model : ClippedChartReplay 128 988 29 4 where
  core := ⟨⟨(69649666837/61637300000:ℚ),(740528808237/308186500000:ℚ),(877/1250:ℚ),(2499609424201/10000000000000:ℚ),(69703817329/400000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP49807D16000N128 (by decide) (49807/33807:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000239/10000000000000:ℚ),(1727241/100000000:ℚ),(1727241/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2431629484073/2500000000000:ℚ),(3166631/25000000:ℚ),(213967/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000239/10000000000000:ℚ),(7196883/100000000:ℚ),(1727241/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2431629484073/2500000000000:ℚ),(7135277/100000000:ℚ),(3166631/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7196883/100000000:ℚ),(7196883/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2055019709073/2500000000000:ℚ),(21397653/50000000:ℚ),(6705607/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000239/10000000000000:ℚ),(1727241/100000000:ℚ),(7196883/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2431629484073/2500000000000:ℚ),(3166631/25000000:ℚ),(7135277/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2186289409073/2500000000000:ℚ),(3229373/10000000:ℚ),(6705607/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7169921231397/10000000000000:ℚ),(26648441/50000000:ℚ),(5764341/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2055019709073/2500000000000:ℚ),(6705607/100000000:ℚ),(21397653/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2055019709073/2500000000000:ℚ),(1480529/6250000:ℚ),(21397653/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7140998591159/10000000000000:ℚ),(15205599/50000000:ℚ),(1016783/2500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5819642491159/10000000000000:ℚ),(50931443/100000000:ℚ),(18159037/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2055019709073/2500000000000:ℚ),(21397653/50000000:ℚ),(160403/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1994513044337/2500000000000:ℚ),(21267131/50000000:ℚ),(737949/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6627992491159/10000000000000:ℚ),(1016783/2500000:ℚ),(1016783/2500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000024201/10000000000000:ℚ),(12498047/50000000:ℚ),(7196883/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000024201/10000000000000:ℚ),(7196883/100000000:ℚ),(12498047/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(478375291821/625000000000:ℚ),(15205599/50000000:ℚ),(15205599/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1260437499459/2000000000000:ℚ),(13333587/50000000:ℚ),(50931443/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1260437499459/2000000000000:ℚ),(50931443/100000000:ℚ),(13333587/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5226737823723/10000000000000:ℚ),(45968973/100000000:ℚ),(45968973/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2186289409073/2500000000000:ℚ),(3229373/10000000:ℚ),(160403/10000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7169921231397/10000000000000:ℚ),(26648441/50000000:ℚ),(1370629/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2125437206837/2500000000000:ℚ),(32060329/100000000:ℚ),(737949/6250000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6971887186467/10000000000000:ℚ),(10601639/20000000:ℚ),(2539513/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7140998591159/10000000000000:ℚ),(1016783/2500000:ℚ),(15205599/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5819642491159/10000000000000:ℚ),(18159037/50000000:ℚ),(50931443/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(134762461917/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(134762461917/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134762461917/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(511399733517/1250000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(134762461917/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩],![⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(1160872352657/10000000000000:ℚ),(1160872352657/10000000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(511399733517/1250000000000:ℚ)⟩],![⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(511399733517/1250000000000:ℚ),(511399733517/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 988 29 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3274054396125337049906359326764128093766783794602939714202572290741808712883626366595709453821521816131706768026480445747040944916259227872102267721559248190719860413505905442659551122843732386755260337906964745766214694767892722118547050851410176 (-581077695084511871260285707/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268460088297739234694524143964086891302802706458369661616289464408235678753713899894858990243122314682450149834722600140589030156400584457369917162748706569326144936762469953743451361640811951112622139586743442575428862182423395584275011440156928 (-290042411533216572605466069/77046625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3273850240277193202150283596278122277221488019357573467187245146742043072471416037846530526083202043699898170466626332859116287635069190113817998001975058131095596130278376006537904021584476257812918805603215702220620145158057811626835728508592384 (-58104146994948639220490133/15409325000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3274033532533302920935893408038037204495200915853569990137261840105882870634931697111106410176864672570821701269125126667866687614683455022197565022993588752345829267852976941144119613563665915067969968664958639281073781113432302512752594433372288 (-2905370002072535228493/770466250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269003244957773681156986693484869513222427171807294971082596718425757587602183383970852515970457158421647570469648251584086322561350662448458614540312754766105690820951117203588078502800423661740413494978669933887560503954283617099502058827096321 (-72522651616807578029541633/19261656250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3273819426757372511351033092352630239784331993431123840808196896300176238096463100200898313847171528507686712679166244464561691924622891186296263531331689419225069006624209072071869520894796087629541620611007665110670398404236489506381507184795776 (-581035996656674305114686633/154093250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3262148083322940068462957705929089154683295040380316786001168595448732805831889321085103923706177934813320470954690872729194933648736853236911071023056576657540274689844737441404827590223865156137849592770184587423506056829240469311408887754334466 (-57896457349121509165539867/15409325000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280513514168562492635871289199894265407966002312205058843249424472499946616234304291002533985636370050677495503196058096877185855972669203202421199384477716734056143827293025095324740968401053379878370822378309897943199931666466579264349255442690 (-582224058993949695904911003/154093250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3274969659247043958770547136678971482745103509976316474030540078704991445819569235128352738942236485409357422439598747195151318346740494599726564729430618918033647400993712849095212637739431351273629266956267142834851389744782844191063767218159746 (-581240140596427599283345101/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268319747431472712081993485650816368162543281488544490941075402654428248224167444681739881340021698169112699177996871485837326211167199812114981867585178586080188438577030398787725914521512668965059039349054342450735408545505095761305759445790850 (-580059911046903560155120101/154093250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269800828043512945312699096664763668597658210271435195917919355365772427561746771822919766328425827861650053418268074927967558027406568281146990708192806565358716847586641620339149171850198884338308854498460554593588681631178580112509991463887107 (-580322777699433618689053569/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3265052394312429844673804051417224319494426811388235318744272315595861140680841056852613190510350918256343722503493172845292385308321240354046674172746288368249791943244224095999193354278400044254634043575747244205013994873761029192528200813715715 (-144870010741689617351412399/38523312500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3250778884292497616613873678768340331400938633256876091082305329046089392985692691870692880116957707253162200620762811851988997556998012589336288635274962539807992524400262752433543577141049223689096280663253681460870582483488589712407632234619139 (-576946776506878858904061633/154093250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3265570519871409653759761137620614084322268673739689575335268267642113222708838155698347414788412638972376577286993196580802323621312336202012601002208041019129663411380148794025189361488449547860704502191446354064074562443129155022975695035703426 (-72446497925599978913072883/19261656250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3279813659169354625323013130159021011571526392440462726072717722490090280315459960737674649628664049150542220354307316165818384813742436348107348593863390878027337316340503480292803315876214645386897509223397232856292100376371846162270903313047812 (-5820998609737058397939/1540932500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280765544276579695428410644240392562467592628055958737254214047466628015059574369321093748349217624559981971276111461333320056552215418711495242382031986824918096184612280856966275237308296747750965963445885040606937122960583858119325032788467972 (-23290752133351596294747/6163730000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3241575148996063970818146040409077375383141725405048122098312955434940366262245450000828945791108128290859085474316034428105395093414459175851389754612161291215615576303716941587281049943618459686844269452089253809123485719850543955330180552577153 (-575313297686088035174170101/154093250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3252145827251238137004244774942812907206842671903040715425278495961875643715658724076451600411567702524487509292778698849664839451956215111859518535225413971113432933267540162497234110089856237034107619263917042044069493021753666867776642469613831 (-288594686640918072274160187/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2536283477989946500371208502578622905980990555556810754698724108138434309849583771325054313939325585046221959260509718115017765155806251356978004341858770916635275123779320642495735692874007567403985684655920272481726803922410149320757192996065543 (-582064135243352002445972553/154093250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3209753326414782408451399437081078794212987463434533048799820221093235449918564778022577593754778087634075008250239786151276860721794492079244653337155028061051366792213584925934813934791624703047664859791519858577915412002910391528292777687871618 (-56966556958120182488469741/15409325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3204357079453385988682504380903041352893882386436688096167059020699561304076248202773350582319842503431848729494232084132015700767747094388587657084741136894500838354818780161511035115151194578539732031925408575204400273156840969105271731491201153 (-568707849872208341642361003/154093250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3226431879843542689946335256947507181913617165756874129415026806304974430168090135420283977663873105675291828195531149331984306561260180408251507709691685930793277198095347677274763736073871776422307125671086049515826536510304185001922308288008321 (-572625666599752192748672061/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2270240511594562412108342500379072974568922794488242532548156375040624830960850000939594261733920480281872141076351172162912886622963267899417065337767008873177200032018296581955459278153198382276097857132103936633035086417408347348554981571870849 (-290412406102545083964655017/77046625000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268647079218104992983509577116287479755279655726222567611393957142939576887098098375782108826576811178953777957365992396080862535178433093352852438948520684806411363078532333509762957109845667673608912840126129947012024814750864162094470587949316 (-580118015884444124675586003/154093250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3219788453713884526198702783542368403056086923738619622890004366570179954610966333500867530977934687365338952944593096037090038521175466271830141306695973512647710044142062677145378160172651463063874884930713973416881452504384084983068493331243268 (-4464426565455139335131313/1203853515625000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3273623449645681377805814142760936253393722530267482327809927706665331357963213490618074235637543955788162609512503266860015797432182002750594905094312510807847295211080141758390384253850505494901212685772803514599258348183312887584115580529398020 (-1162002422927607422363799267/308186500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3210337793507983497737871083853774321602802641378167484454106728714884924589451347749326581569257789363649213358535661414057191516638609225531566322443302675284615880488350067494792349610567419870772569159007187584970176400435658935006395106431105 (-1139538626530208516812555869/308186500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2633346091472053906723481142611768438776029451552624371244040261581841729002661845226693992309491950275130917694329495400101802739429433095373343238999142670106699743108691419478578123805090081346730668748443489449528944137658844309588423607931143 (-18197508908099054180232279/4815414062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262889326896107546171006988325759177220350939174879662116603120666112823735453937573636873198884528553663530858922546824503381072981333862134441604169174055565162084644765994185546176707312441566863197091898717249138596448401249998678580771860609 (-579096132659124169471868637/154093250000000000000000000:ℚ) true)))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3226394997388710976624200023157134894292305363710683745788718542393562379462937853254682276019281633767514796361816607202666369000601693083218874768342884216089275765439098877774689237176383799309023831599802998952999277962832183025016133765562497 (-114523824246664608624855507/30818650000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3202774155339656089599673082896711607291049447353681682222103723027760594217940233209009449663220950147808684748003417957256771771616267479029499849959038187210190055318353520773803914643841143164425920390209323593921094962566442770878058572284033 (-35526681914226852150759879/9630828125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2208311666159298932112624853588322346129914297007798112386342612984681121423673886165929165833253623412660552875098663625308389406723718168585197294113561611520566366682550232426848813058116106815153892550358236302561679474324788452445965728997505 (-29031454345480535793519321/7704662500000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3246539329459755057879800150444342917583830415007439729259379281225004903796855356088145940627586489241819072849964212416607012302147585389355709673720897291691141264948163984953644757786576418215005250505855811259963792193841460601149743655231748 (-576194364118421867390586117/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3166227002655423539843664878573609893469095798484406112939243680436877338734251077483335397459638785408284511396752910012491893752275711282301992006319206701399109191432464774214667047449380207746487068744422951470798097040003971595037108972687489 (-1123881144601289954212088391/308186500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3194967421160773593522730633638967838534559638044092643066023855694526665462825676091567384971168979938495215805365684011897277833865975421924258246653970490231493905984736301287514276174507341420797053729558693860554746717021708017617546704576641 (-11340827462928555892293/3081865000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3211010273182311749769532721251504205020763742902879330369376236847156381275506946580340304513820611970482075329444222435565737103638673758937449685094191265400919343018246990360480508847404505575646329278194671465675065262441174260874565744009476 (-569888659127100370359005529/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2893980985599196227925442184592957325469016120486105122105330572269364494416886284086370661402144180279019956870432266378527177988455504704994778177251240354541419210922405822260972901947030255386808963084455584480239842797516005078049390022828292 (-143138296078994659760991633/38523312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3162142948003010584224062835450181378393963353826777686804198183427716505287076136608666685452708366226828386371088088194265867394194139398408637055428739225691121595792398260331012072972941362464895380366488772643305526804023600448653872726691969 (-565536608530782367208193111/154093250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3227108943777794234654238508415948015422879393000043958998063046881926862906011609005104805646873129099266958038628345892181833372894443007016296903598270253460451900167259700246326906589909213814309058356429075338769407635818650824133879815307393 (-1159309356054488844813652899/308186500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3280405810107312130349344175708985947681346227767073169288992450666740160500712762619918488747423657970455904970650151304675761027209802910907588594365657273137529927367593923541477888367081187842417716476739177474043161310054940929160479715303685 (-582204947471454155190680529/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3197582116320266417560206280370674999916164911213081587205419490717277994602825443736463122515897542523090758030641903595445152708467909618627295701286811771237447597106286815481256011554812492400841655979256464811527298115741579439151324918391045 (-567505450689569054205369471/154093250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279940481678236323111766032252854350782298562502594961008290609296401780589091358497589746335812354562797595285399911027291685405540501179260047761051663158115847535434189960123387637615494122459984481362101824725971806775090695279052926406041864 (-116424473162048698659690507/30818650000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3130644680403311698619531433605082209872967378477770557396483547930287095007746733072682234864759164112875816888548375739502876856257589051069910209453633756301896948446961757866584701795138837841025487456406067857427502076397509013520239375855745 (-578104412294318839891947519/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1378220577478665995015238929177052919097456359229112181822519992500037360138187582507684417398913593665519632491443741010028875071140544040754400843851957953165276818204352673137274591234173754795376557640016883844059863403446027215309888243417353 (-232955537949342245811207513/61637300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2901367660915738632080952428548371900188812627694177035010158847976176765895762952507779757904589458233785186204164079566774551053222652307531401864069595690117951738275537371782336730109895693735482702149885201677664397088110431654486169737175301 (-18192819821115407313890373/4815414062500000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3232801578771345449645116627865304498568493372336023157041949944034790632853363870865071840728116154581091029002965281708638179056898518159192406923342603213464077612197669244516775351755124885456434813312680173562911747446547803158367723305201793 (-573756157892169479564370831/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260894704985009762475127149932836680007920938262862736081830059295356058281819583395108076581747093181361714477994971085441214856820212612961223347542226643870426710103087240255257815049778386926469014281493238832169945408691819352421423670776077 (-1157484241931828414492480091/308186500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2786301955450414485760558837667828213645816980697642475894594394749168486519237334974746048558062455142592363733760418917204418091767441607038421693044338509973243291939568735207996621411002335898798585539276108158372966505683160908629068716368147 (-577253998238960792633882043/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2396614231848521038114293966781775592791278685389094074136601493420609281294971384909926718034640320220812226177122756293523922284712597077812299582541498208783490852491065406087325498177316959196531411922043644438185497632643571363031590952358017 (-286739727251573041080086991/77046625000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1645195138421731434208218105271004744824835887873290902122831804323609306039221202002666922022972381525071668977483546830893166027455107218254056963941730514108657448330792598645801304476259091459429639045608537896598171986361033259944947285864725 (-581579895505373685462530499/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1329909224049637739911054535907118501067703972924987460467214613629544868569993103389524449634379819318716248604136123561818728905121961936505747741920475478642791966041168669686795834925743307257081715488116070198962699132666108941642261400461590 (-290364811300460739540638223/77046625000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3243177373885945902953694672477354986955809393175509323740593955788567235336171658585075472241532339025507414703770982705247764924997144053845230103187285531062275695432129483443056507424664551815088175577297330002699393956855360794481950263591184 (-115119532113798686497505853/30818650000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3196872363487135846007907312737937212222595896364447676654694048001332530179508128095290839488507730358300045167518929678614976856252338291705366614929659603783024452941974728599265141440364889995434433337860287826044786276419058207787731687112833 (-567379463603207680913764953/154093250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3109853993730112375301282880261516904589877974849629178513854305870354115657686935298943955206823809519323992353806043346671750471188353891524501282733107462341625179990815040144368844284235445207536142949055228668375774178612347546752083865284737 (-577050455011067190484937319/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2524642948075334493555635187260040406243395900724767110553154954437617649428668371624676242304279501857157085696379528981000892857950353415927358459752751165496392917320058881626261326593864869368266100546958325438674795239930247209224658891513985 (-1153021109948353260160605693/308186500000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2594720159241440721707930664106823523854032364522315473901139585379036646094202164956781762567619600994426163941695569653528214972969008918700929356689884811871214000981186319563168726965079258535425106308807056962083320379621317850128656763134213 (-144993531735275276827772883/38523312500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3264925832272862282443603602663422503309040784325416705777097073009301109491031817540774950376040080199278671888935459887349951330088560162483447347486442381674941257669616563157896895037183780751362552123168158667764286754112634342822136281022725 (-72432198654736100323589673/19261656250000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3240700753509689636251742462343190046659876320796655263091818351201957688224495443850006693891452414295925216196932747040130293771936841874740984237824328708062791857107328801918216108374765817010880448461031359800193313642751306016085430988423298 (-575158103100578575336893111/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1897919866005487281939017471054237339809706665301577303991635770525485522818638691128925558838215569878815791504853294470147497877993385953084137291369897505972726316568926185234960907259873315349812240157575292713657882253048457506719534865428610 (-230909877506628352852489347/61637300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2210935868448744973975611475625643462570297582653624314027869898454241553744063640104182755550860596495397653813979497179213342562857953977993423473518772049661338599595062924656481656006584740259830939095310548719648175089584094205181546726568207 (-580342551039166229697956889/154093250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3271969547643944577064799211681889524852816764533633912487042628640889464128877154314734123798390910017407358343870187193924218085975492196211364344056303475918953218639618201012289426083663172857125329347606448757512850723256309431028663413494021 (-580707675196447442392816083/154093250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3262273056499694202794807121827650212734237901029162442612763889746712256049201665751203717792672670915850038695675891926562078475323823558532949480466603257132470189502638143403536617947555144602003530213829555162518777700999113607911977682743568 (-231594699727933203884143599/61637300000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2670768655472984460670308154017446387840863059340712677116798486371447008434576706845510998684673100945118489156087359325717134768515044539714677414209202578702045954972883950622994206927205432960060150984085024534262644892895366777285440775233804 (-1161256998497796691587833583/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1651744456988320108556079048086340652514005090090281814776562565905912903332692773622042543422243630596454958236439991744802738453418421288814092380291249845901905764543716970003395410613702771694935398192419144156905992726353075773051587057676557 (-582277190303565541195929093/154093250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3196345746628526608024907225364781498319240331236934830906272676914671151491851384988231065845968037187269730602093225993791716238060014376161706909767607088583311412683176693110413443296122350181465478471726478854746917526764052542776072692113680 (-567286006651774170473550273/154093250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3167635724892095522217305213394646431532861541642055912080677373182855067460416823202531908326966989080565823461916730419404702913070375311911796707263403944966396470627766902839162167155893728188967626114089769294445841117529915075486056029794433 (-140547640937304319077310383/38523312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3188159690987980085157090240810189985337461970230187976785064261362333706349252706145468235009975864400305423235444565184219602402241680695138460153698226188340148621747505141964833046174537699699639861962535722534182018867837077905648984145211521 (-578610265720912996858293501/154093250000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3257118707390009356031558566264820067530197651550610336685186168437996776185851608266408756424655217035207317917338971441014076248169661199256091242436980635279974721094762079831829457478949312596971106274969407614605841963373972347270966255050883 (-578071964966995390319898393/154093250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3256352276434198223818031508099125909113045145857010268668060180472134490893737259711447375499833243954735710340042871168030898861818084434597165429925042360442165523304175461560720184703160818325021300468287738421624675001160769535133523093786755 (-144483985926969568288058367/38523312500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3240581119953869119731591019942213433256235470571171206719676724613589112744224485811260002239002091041387612258508376150936535198436125544317010580721342488100525062150578495726147795462323698876879618229207980951032324070336048065397164671635587 (-143784219307927858884159273/38523312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2741680827071356836569458950945650049306707299156098064325789686131609296828912213313944595852200193911564801874317707554531688780498990673699625254953787477723555309811941914043269982013837191438009386969778076428728347375684532052036729210839322 (-1154808129321900982320820839/308186500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2970354677768999502461302503646547840488387455145358407723687543838156827325099993912902542810921822820928777657859625573445093303610696579578142040381626550556204560150365210755675220495040494483899334771818648638179734313572431078308375944622211 (-57723328205018930137597959/15409325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1880814012667463890300384707663780058636260120768021922763777176414645214545844926330158267684968596777481172545114998247918695552693465673902598735014194606984135487564393792403589085669651681358839757735386528525630598436118104234661359560626456 (-18191262376769165217254457/4815414062500000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2019219956590103514844250360553073497690269297258514769296582533033497169910489852007516977976616857185538054903260983408646262506081249811451830782990830857731028886363160731978664369187206732821713557738637434723053215753786250599511988049080599 (-290425321819793167561923219/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1069442801474651300906297069101960395274474251366942168965312072532786556534523009461257635424238585019547793997172149412431234914948409884769178592054512657571219340963989849944449743028599050154296790658708077616433719028449841305712661947490584 (-290128110174641781636740703/77046625000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2958617305363523185383513879491803350450501080914165572197110298187324351502171717282933593914125424309614306825079602790483788171593407562425273097870835214735677123447559703674928604989041189033065599102415757749147597184448606311393195765182745 (-58241111165013782520679491/15409325000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1943000253878609176205498897609337398500283853761886928865565150882433450324748995945208928976233427515326374058218394813974377420168489046013131213168463707898791002217015562340753890838738261984239334523276626095787284940316263866413542153437465 (-1164017508042266812443841911/308186500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2647945787213638693049314338870064135836408287913939584570556265253304003393334445603227616090403633068734084112300882510646580118695058743174610137794568177502717318246457390086988572121087988716088871951331358534253394977761725460744376098197785 (-1156297090206619354671045573/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2037446270775233656373632651959276231931175706905195975182502986759932079296962708689827088728076572338335921243512152865368672261549931745485462311380134816926395395886148129589791890970479226033889709108397621792140462440128187161549655688884505 (-289548621138375178202246373/77046625000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1580858801166090065173716950856172431509934223226454715196650559106440815167097156620264079345802565645300259671546998785263482610863970674548525901998385250413929458974270757626318071576084431996650220809904226451817724942786276444500918518620442 (-58055387895328272678367971/15409325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 990050582521263270843204663609652413134705485761920412130061235099326418699830910979406887098278644095569934049105961843382320107699705193705539013515230395712515392049634170919155137230542167109348241827052942410202587293534903377148560755417370 (-289549453658039830761924993/77046625000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2111172448652006757737649884195747208463047787649740348916523854192820036700038315436847886604795634964046260903576141112531598048945840904198164919955242586740871850855723795450463445544891446641449958046517774023880598364297162904240574862819610 (-144448284342461811148531773/38523312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1149508698261210795231188059415003042912972861177817491680061438320885026615236083837961522457905526862082401663328480334367929787802046727772065394389052803749600969553400810906511178961927610729129894513505809748777932956225894294154243864940826 (-1153841778404375813207845659/308186500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1868016582248747230111651027769633224557436785220376359618192288760258580317250949437356184911575132811153730488306802212290403519676201351858150507642679569505505404424815340757488106617897482816814420606371649586535175635769342737048236396699930 (-580243061414138391595067379/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1084643061313028554487497957324799194357101466850642252350945232442847358291934202388479660640723485975790810570506029144594614088692367552198895137431650132979492790813369770538237013613506921570379145104167743282331383622063050343554854438826266 (-1157696162452247190672179187/308186500000000000000000000:ℚ) true))))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3084707088018525702364230583537842562289243018095740479702579581289738720534385000333975573744157929698551036369257368397451972488558117568794164349090032297303291264707484828179339620559379905140755906408914167154087513068791891246271388372377861 (-577633815450650660438052939/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2682171481091836294779853307899157839374651996645694977099124746525753822495239093806761397947775122881186718550623347763273472756691404767257075301833768830346399566646598045510536069568544249022575138499534320704512237299972715306733439479390469 (-3640260855521018552512821/963082812500000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2452890788986938474397556492258627826187058154814873288710837646013938971063424750175526810724899645205511483690564623528705539951689943558638517019364275184878744855983197629459491138707641628627568602848209498651603334982565426139778653451657486 (-579914525107014852439864953/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2336256563360936363090788432732238540413621934044458693883779094020975957784372437550204105316823310364703822895845569445334643713279145512989691778545176436884896846123221795140152210688499489842352920229356922276438344985275870421731500626600067 (-7279528323927237413654493/1926165625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1928851274237597085868079293965919014861297102746912108104678866419388673271004602011724255631535625479010391631945916945221698260459424812930478766722505341365477685339120956432617450772377329606475909563914533302799932291917059754949050482499854 (-569536257296702373292440357/154093250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2449834858809894836689227459730429608827537192600989314971229959605096612472605117075918770900385032657163257227204974822683413095539386525978912221902181334054946397669942596278458945463730602951805378043990849427887756451927538155740397790318721 (-23059872561608649259941/6163730000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1850354991582833350102144253504500411804883645244082480415014407771016564799182862820403207843091627054511950394081831208344488242435918535343099167362421162632402940040025318392038536675003971777196455400010014515822484906505828685898152311726362 (-578687483071874418148890489/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1354179650520339584494100860352102598605453169925773187139534983638529212569257626401133837382936796838189441412770406963055950175485112240967724017524579473821639750576223626620736056443185098333649432104521195745831518642109219735847197811278106 (-291171199863896408673703929/77046625000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3247642937942259466203718388165404201990751413007101191599954440671473820529457920607196639300346313257296688156287501696238648453044318855325275139805134972896213526049444468356281142691468093670892181913453108113947360823426880372652415420485763 (-28819511067237037842080799/7704662500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3262354843864222066109487287977163050035326621521964324485370169781468495063182208900640751230420408337019680849512715532949513574151282127843554307711112383657064797585164866976760517789276517808063013967510156005167975539620078906070609390252303 (-289500631790825350831722609/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3047623055984721362921189976640894460452905262729746824716822086693946240270891417614031094370980013876138777641148954787537723331806444166890761234345528828726167251911119747350312386266643136808283277141291972373523368667154376110106231814205571 (-290833222765731203919756141/77046625000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3252363970301532397330271524495116067591135832905688656330030727549603096282077639780975261710523200753296688615500911764508594161611350530914363986563404912793058229673980823686849224696019265834923642355028316191794560954493828331907124065296648 (-577228097610425816931173421/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3205993530011099137928986906499411062504956805537469358473641106097944960833688534441420573084114366203396681106560331807270707286872763522736398818333136132147754400424447037018152273715577946039591047934867692874295145612565465853423310577447176 (-1162246536006473792043727983/308186500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2100882634457886828035595654738018560781503167708198857934625854661867801125247215551811113042514863370488184666937927023591001080045684844385731440340535854042793278894944980807737700013671549516766159395628482283270395009871956350717525134262536 (-29080686911939428242795957/7704662500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393813483458191965579340074093868947006370984866864169379859593229963808470764267868526160964895743375183233139390571035280885979986196409083793813412070168399939237009206323867172531364697511063528449108026238808443829961852933570472874572050696 (-576915053939410649532938763/154093250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2885316291547639358365922461894948562833222241862939208397342672159497160486530217500631212611892868882881111995626733360939526570155626282363694509814614556856604517338731357423663802935885561576504052713651104656903261584099577147260759998259464 (-579269162213541398628431889/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2246075861712188427655861429457066021939578311987029433361288451139169633995930029676391835330777601771943555086395716949088872489783653054802574883263318089063274933836048464511483902016313131363918178454915385492111821180352513330871167838564616 (-582099293173750988645759301/154093250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1805746964810259916896561274800172300631948632798388058590040534822082453414842779299179976783106935029989687364811651248035033653091986130882311001386876257334045800079402159012139524852277996791960778363054932328295309403888972341558161531650313 (-581939050904983653036090069/154093250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2249702949000498305151100374329752008342410547514243495978905427125854303770596907931807035487235355483290765409244421284546270426074235015382570953741450527119935932921951038420033535541368216482437162192497778751164613022591344382686579418607881 (-1163511943174598676512386047/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1533239228187541766002341497475526448773656141358604102505668105789751562944818962171550327248550165374675383035002790160792368750610321594789683249646363186004434548200487284890685936429644926723664318022502390957138900364285252294313150376796425 (-581940177034867404007628109/154093250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2011584272609583201236362288373607063080007156379233234751895007408623705653304675452573435609377502229710074521532373912059219844208766734254185071861619240005663508602817200405712050273866770500676303699678149074148659480627960040098218037416201 (-1160684956420838888852259909/308186500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2598179113587702525374713557160134260075575865066959797542800891338393712817562265672124952974386397829049578829581197098786875279543488669533286351315804972715280744058194839899089385155322824009088603933026874105853999297895578094307325547270275 (-573158186851234629716084643/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2562183296299958130964295532814300961490434966131645381974880923876971195672761261632737898664994288971073117125050823623992591534541458176441905946336228616728830400783145533679799054762596109617193891958266712038388665624927932360429811183108227 (-582403851237614578672222449/154093250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3169423664402705568852337803526181530391165057910524302771479357920932695511430155457138663049377498656987301943478862558434754401549297147323887144983348532968787221967699953863156003046645587817997288788140918268183908613792733256656946132889729 (-571935634870866104571469257/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1870840330079483522338784752122451732632476753224874672000299652914266308927983508016776688075165163316376944835895067506827105506731644026234442828374777059304272169291794900345918168402247114579245721749842215584907465000794956195462377200828696 (-58119479473383015906834243/15409325000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1941616250179815907672150866813465905570271162443875374057356615479964057375774638239816643312624334915021405627459105874626505421781551016174451121809413578871068076938491352211255815324086441402919425569052538294798816631726813840112168692031758 (-57259517010420209199405531/15409325000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2319645497531377155545713787260206122870858326172363402814287156772510282032095712706252719532419047254169504998199544362460850284756457653320447090667709794227680034239486862647725019165758756238409869516844086589982490649670309205562866660364419 (-1154990172710954547731187537/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1473457509446596728638304819890022684507849701966523106308934849240895168464048551075607832217640859591205719415610234591309267271000260620816674218549168543268708658429638177275301623631110594682595066599738457476860642791374112154201750844670232 (-290220243617966993760966513/77046625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1517667044216011771420489422119780286854162818277120195554715506181428721328111255892202432226660614569476963584617720033648197847020136736995595703539135071134726626040629269620765984345210745113847065287132241843013087956656877950119821190570254 (-37261952018907339028402737/9941500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2434126944278951815996911875307113719175010188225360293178070048477550236023758098524467244697854044470875125442803215256864117101168627067430897922666507062440414595284672405611316605028217796708054593698605678837330119507019486910142968386158873 (-232910825594378809671893367/61637300000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1884508561508044109144109792927881961823971904755650958356098810554441960276188265818035744685816198547869636901879952591484908078522413192952562431167309083987565990566857099814522501563822611225576481364743129514871614440515407734898831100608794 (-232844265599785103513829711/61637300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1386790929544770031543241447686086674060866544717817753103520945635088549528473654398586980359756154208310053606132728146054538851395860351344577758824102733525398594086946143541085488643297119591092781416704462566007796821375393982538893939421466 (-18756724608572223612476637/4970750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1475752869227389974871644642891440470144367536976341531878774883198686192474623347641340755898901240402997052216597675367219799597970811496156999180727954017815994812925386003717043071321871492114798703671940304143288816539679432741281790170439951 (-581050528256021382785863587/154093250000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3192351788311750667568072753496161093591132479156278302041682113715532856133618150837665575651682604686499460393365457130469644887628526512683429826276997048666834366818929305325411123361504704140828288029348729686899173305862563149869817922826515 (-1161059274932928722700250149/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1915494199451283542034763126124880520562129283798388701966546135211807466168805669765852830377713661415397414576790493892594490627897141206745608704537664001911274074955555689096179962210659661830504924341286725808669132103357749359206498476109953 (-115244408217724357352482023/30818650000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3272926043058023602246556312339271581684778576172875159858479726228399849999627151931590141652463870889002918246500403748595061750364397257004420599221203089493902089610072466551096887263975121718761031188912394954741004152330852005508654475616385 (-145219361351592389174054817/38523312500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2434424400235293697931962981882774286475841004381352827591227333282642934329851814355765019199967705535118729365876089763192864237387152582960882651340653205726464720955462643149291336847567407395686506519555664529843179383522638309321291818504467 (-23172422361211961251191/6163730000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2027511554396595197099105545603504330533711661539431772453680961255004216517651564168697814460501930939600974373324540515467414202351535469772578012116091202681065016557291665070288219653561311286187283064003882090724156768274143493497393565651073 (-22991186402683413873297/6163730000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1921174514246293297568940411236732613387525375550479143802474631950496110709885350793588614413504638376024376007634273044568727251207351819092843827916597708682826582887996110397220151245920897377599024142174281002616521183712048661159743494705429 (-231886027952278108965429381/61637300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1230723004252245735419095643596842761413954269678235228446224026527395808931247811585469836153771995873229009976349590725748716553159623287746054355505632109921075319896965842613546648562519883408139883743504273024322125415777631592251316727206166 (-1159362207325910588656659897/308186500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3248840107002274744178768162079029254289368719341000741288375798654592295808882366273086295370988090903793702150960143497937245460043122012837969702889891758744884018246713500181546316951148876795048637365675350652581758210561207482472066297798933 (-2883013373140621476291/770466250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1802367010806868131182985866321810908857999333761356261959627260524310102115394521389686181525740962636463215023203899273876949577838754155244946174921487688376615095157747737046967170558796695106488557891909163489252298950644032493165152097399061 (-579555149038674896513827263/154093250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2632519778621004961839616780288832690460771629049127414503346895222416471517149542190370764695348245355707145900978701318985384735918088794455862641904855323683582146595274926514745651270597932780838576064945475000687970364608307828943295942635798 (-1159894088411785566501781323/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1136056604269228744396737542715955188278622413415721552646823736755297822898657380462393872132466416952363961665448237210018423475531961771796547149336723663240251357559598225992688306984437278987038314627293992148894473985052537871026734420021526 (-1159246808540940841358509473/308186500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2447436952260264912167570987166605842417075454485225488877849462898932876166497752180072451501855927981389430194839844977495271783597560957619258190380957081361709928457344093085107386316336899481975064357935127420231871452080659739832909791904019 (-290174559681800132716832151/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1570713781863503285746476665587837514370368584764143089431295712814394411547222113526742246054547592675940361130103320782705158157215169621426683794292106187285838549442891706115080230766761058497025574065872318682681209980173886467747505332257043 (-145170082950756700937499771/38523312500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2850562339854155873941797114130257064763044187460830153684891340220374115030125621250996132195218867251143814605414772384938561936923413335514969202997678849259897868234564374029345241980119955550890842795766094851968600327778674430875437220069651 (-72266456251930305480753039/19261656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1506007213525248888089702476905948804785816807073370735928638434576162249516017289676711732799285255153950471165243637199966446511106421185144639600560861190224951267849435386327418715794973932759541761556676260760909640505602588818541041244430611 (-72473866367512756147345329/19261656250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1076004856990683577382398854476939759442484351721019481590019834305327973182605384753874481652012237175286518104161188591113436758911557668518270411538941636937038210256437631087686043528606406261421106821382906628476576660570195584873346334830722 (-28915339837604834197730769/7704662500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2253850948869445777687797513673440164680718205784391842380029138570739676112131242161871102332455552506347267795676870328694944343478059870900221118888201552059915986228780938205167540232282199297500027574835016840672548546906490673091182605484307 (-145397529608444840774758329/38523312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1523348400888276233836070648948569248327650689468554200192625722613432207529936525569810846962489494877618777329144942090257974302877560409571860111803532375485087373525805763923948664881076877670531385716487368445350903215499786858734612604322067 (-72698486006448948133563699/19261656250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1011697874626705708244878657637008906140090641145602578695990648542250652311458368041416339843105034651617772674114129199285130070456919169824281520400087677692886500042967470892679967048524209175794246239104576617654188881207477034280824361660545 (-1162524199454203059250645797/308186500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2028875449864364630832516857135897492653597652828073483475568141195410840475461602392884581730076652875859477296875345755617544827269450366502822951405543883031664238777175160226224690168402911639789679287823727948946356958034220339070918156874005 (-1159009976082471460025377671/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1200541382986795825504839882957981649811908464102346339870065244201448072914131755939071901777832952826118405362450802393155053572983617205710504545593753604520118770951344792836421250719805588177033462999235847664284203369335962484063644532052245 (-1155390715477772426480528643/308186500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1216828529177732735999337169686748707055203368436012004872752621690845643963896236831376728167505974200780203129009885420438166088294805018798470211261486899305754568728539923890856526125718448802114854789650319523667634672387646447146791523406101 (-1158494364234881157529610457/308186500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 838795218504875955197028313983469981260223038640338385809977836271244268191343066881847269297326629892391020644045592542103733839628672562735016354912941806393088782220861856725627410982014455039766913814601127606508408626212083897390840611938582 (-579674224163702226023819973/154093250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1706644277521798632373181009535517813310536600424462746822223006186540165044818354063085074227825591359343486297869083237294745192664828041797472008916298204946802479123260712543590483861060344484274401725923320297559296043224398012962178570334485 (-1164399758315345143529331957/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1704794398408370516611184081236848507748863371772983718432721949658349107401501577630510352165412386254066311023412404527354210026434465590336092105525867622693551098009584109569584362072825263307708853542929171076948352342144827037124937690239253 (-1162306134729127761347624361/308186500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1006732443910308803550426505246134082486966132753920509467720333210836793845839691458807188194083533387844382066923330310840287873571533406489136453602932566235573329777052238552105059736435887866920868047938606149419371229626121142803166093033749 (-290494494419292420422509329/77046625000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 884185929518440431766874527236748979314601779008779058845287453712778420766177634376349493659750415721972386620715045734831937149902449480301100531323169563911837729357090296121817975277274859659921243361158710245123444612323492686780559799734550 (-1164100043762651920984917243/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 606462294887190599768490690606749977277216579632678848750181188071980683079918010096477621882011987585427600523412653926772998220417916271266474215370100991430214827495987295133914158906116486283963496473045949592191787748075821768708186400624918 (-230805715610663842737763149/61637300000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2750110681989605831629950879487131192441610864174291389942473900714504226127925762530586858209494973510371435231761172122347407507775417230142012393817796101215257749603192529343450025343935682464609901745708488430950214198555915578337650897445132 (-116308376583222057016911903/30818650000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3253949994000096941491352700999972432483423861134778596813871246646922141724528865536415761089195045870499597341066912491319871142829024729897519982712649500664485503150524041567347096629846540491746487474445275881213474828073585722736169444683905 (-231003833034820992074130351/61637300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2931698426910261822675758575590979151596033669160593060874950341022764910513483956107085758730777376980232801726133130713266793436736049652985275613927117361758347955485316036982541706659814006122596266248741671955542294481961414069284598753136908 (-1164840439520637297179763039/308186500000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2540305228382503111236073762518256782583301937622440273566605622992621054187189566580422799261907472216075819892074097428359535628759698377042624150803518309866250721215736784664292678850042277283209853214173628580349158685552209882051206389289229 (-143978297387142630152335383/38523312500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2328873795084100757007966982977217409883334493631258333934691279987026250015244675724788023485485515460893929400475203588363040638988729137906469452548036692247136816867103779758513762248534382411920673930960631737975170995797624786285014518046997 (-578621215763300685013297143/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2421051046116868779010300360891071135490096110577859953536365192832405289916017745515374385409554730790187386006566472075607085593151486919559459427052992092843381571268889864411703462522698308745226123525042097007858436604316677979713507383165206 (-11612778384767870723457/3081865000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2039194436621628386174924064495451391837127412932562979972053594548478544189155148057932437040717437115957160980485148978635107714272936523468151495003558223574374118117872896478381105928438513952588770887843980471364903883420553458041163344769299 (-18195258415089888976567359/4815414062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1268469592079523958388183247257707531742254354591885519442322285232335956973925136711550307960639246405516084878285042106849020262788665171644396103618445623978453611007108311916952799494981646018372067203402760495220047661682312846818615751090306 (-35714149278599253870081297/9630828125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1527323423085939855279703325231145831055326039215023678711832481157358976176690057299438462709213650210662800967972503838259112386438706805726658500072258983231672417262994404243270661549982751540757973178431354107590473620370989747641143609426189 (-144895441447056173296228761/38523312500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2346870427428335666107419983928528210205482202747336121103422072743190066045307096174122120399397904878929179493107079777251863843163725504005895369993758559001047155885248692297453467669253324089655491935238944314979178621554769384150315675119891 (-289877141757409200177857727/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1751393947507208340334954108991619443667567314402644676135806211614727357526947844818027203660446669491646262986609506069550046847254621604099062691313496920930715820318155756055924938717163251399940201952418218306733444301462597140945328744812819 (-23213778245498746273401/6163730000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1428078936303054175329603663394514368177171806011932268091270204063328342237158869815271337168501306138750420175910659267440574302448933661220467786263060832556722967243981073953061000226719901377832634540576558783076561152267010213167872755257473 (-231991827427899230540730351/61637300000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1428834531735411700155678317043696068717955185549580180495913125605797816144328595463855030716185463496659333566520682102729399943427481047968751854498741820709331410798360862409823652818385509546348140077605865015671803343401180358213832273654037 (-291014218664189338154891091/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1394909132929076089066220081096180977768974223768558239100337571245462821191960755308360920435275061074801469699348993787728691776329320569226770508779611559714806784015644520531687317080275035434702665213811163811882385895178826749746387868840213 (-1157252028616711129782364809/308186500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1072370997500214997897509192379340814057436125000870175611766886865572623854655584713704777274358380622333744390664207252359367801931885588514388333414715689724968193212053924312476257881796707076943297105791750288924555233188529754285234706710806 (-582416661790246557824414493/154093250000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3083104732893986643897682985949572730485679310746838493596719388021130054569168269132395743913564845062327367601982325710272219450162584861577436555555335062507482289438576738485569854599709302526749815275325495925439368795236350502620014094209153 (-115426817164798489902900789/30818650000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2742421523658965323452175585224863662341380998845536268707448118896217142424325900311186890942477529072137925711012152869911662422056888919278015284044282587458789380900077796344361981934477028039602276725411136338710470223479769784039561279774995 (-71935296285527436724221507/19261656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2122318451527467894340042507468871132876230348021755064592072596381080561845920473335980554258453299780376316870313017862020884394329994219693311459412495049494831271139738828752496974750729564514592118635438576466914835009243251620962952119353473 (-57110736227657438217758811/15409325000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2388441720612291808698327114414071433010128780855667664028395261002872980800431091256046273143783666423381485716884560414204668730383170860943911305442517291763304699192351333285755754155816351583501185262560622133982535648210457701997464268251404 (-145203924495045550472696931/38523312500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2810412479809384144554096639819466668011945269628290688192631782360741219346267392873007929272976005118521798009166431997860203608980259202266129363097323128055419347143937107762840278852243888194060964882209691721245403514282509393190649330188417 (-1152393741762250197350719521/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2162495452474735944426230568493954775242035410617258843903559663873435871545978518204111244668473920698556931421952726157749471841907442063807066318423960425757031978585807206297892352839668274698055961962389694256126186701968228292083179147297045 (-3623911192375692022755267/963082812500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2204045491362687052167146507156673853713250219970333190158520525018145484211097642582997762007666157415624686986739879106829000192740934913619976315049719426444401405751144553357032697771176862349906884043284355995138436276290106710366510557602070 (-578454508652395729731278763/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 565345442514994061787730797254659309128293382965347117311445894199420005167798106494322897736953165521628424436336628230960818648430919751994140178756011520881906181282291371289219388913801961848225870933902834028713699140886178916219513099518230 (-1157010186905802968420638977/308186500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2157062270964645614903286878076728461035774168215332518360473226629796673284083598201974848491980559239065568885454252943359421946839165659873984990671524983205696551635271834844140411705022086162850417773369620618914588090796485898117647737573505 (-581754080195746685684381889/154093250000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2566271075663558817130604182919281549126218216516864858105652406662671584681687811958415087906280521877687008962376626469286889726163793710738263121271452188210657410457008065133423000365654580278317541902926166985656412632525170414771139697262721 (-143904828732347615997122883/38523312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2372369565792952810753014551685801374964609385746801700670953210623589319451330306852260634938091086709929880737362215486431686325275343507199895988850790356633090859029400920368351404233343859704728969569180178219038425497059751026804491042910337 (-114350745760922122730811189/30818650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2025083745969742574283983675217912466371909214520595331784780556005910571359072583292329853278963253813053497343285759511038948929362429176803421109160442289692658670200829668778736458864907241746928409759098448359373703995889354604848256194072705 (-282647069948043298580888877/77046625000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1913815578911669283994642760223918007772806514667501406514043532360823306862890934166981348560812988625210764553407402125440856674865156259339435058997312335020678326881459775533789827327647718156792173591987704291402818961530011801599704058609941 (-580287733668913260302527431/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1635418735292011986907531216486726921616374565129408646321847869724540348918659771505635636978991343739514701263109819121580268593482631029468140219571995852189987217512279718032236515088216790458291482237932177986380741898124998777862761678123286 (-46520725614057071493192087/12327460000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1438852546200597623595423192624487998261931488285504122654166839186074340841812197624092160630538602829603387656373119997742157705432573857709620262276269289272183479903724833980754817361769050375959244396167733633843169178640369404046921440940161 (-57166912043080354720073031/15409325000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2258394210922061195378854592386127391575244597763016272245332873467785577642062878239362636029483545094829700917125914861117075507997683733398187184509452811758204195820410102195967450716266744348079942756106494561769753779540162925502097969664129 (-18093213948616975178659467/4815414062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2116402516191209003635665899336271720754256952292259596934937088509851681997176680274159427621230016219478016012569173375740846775910749685659541840553238175927596838654285665406321509893086094282285725434022571579668028869839103316019922645606529 (-286859108932866391041064683/77046625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1885232093167874101669263096007382305178117086072855987824827124689495436320436726372951557148651775362665986090764259875600299925337445349092086530537010409670352234357188938506348373587429632640761368100270681935497467111333600530057569365868673 (-566045815959096510118406889/154093250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1306059169004452138647370806524397648379642518017548288500788331883875155428892611445320167578438463881896346118956239713013744439273741166901824129654053048484952657108665895843417624476651512896330121476843824243498088267052810338666992041664789 (-116283464267937995847660021/30818650000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1972536927076197634882638334410028506776449242576835073844301296831614647425890232685122979590118435307699119398745679203854713166337347993650452290576432765975857985375991451898973399617540193836631743409027539948823179778919697887952297446048021 (-5798911212124118591316609/1540932500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1633767229607962184948575031123902435448069332232375137961147483210210416322265280998781528884212772698780988552987944677829802612170194331058556862044202351431015484860695735490708684795696151519958944465830748780819517429525249549341339740336405 (-577059797006801254829757471/154093250000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1379662405365119862242833935482732896384188146597886723629625723652250244202196280743900059466302863351937611732971058179988984274101226445701282270245949134511851833570896081597859067700889904913633227344001228774567141405763987500854284996456577 (-3741253398327040331186877/994150000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 769770511741910596134671097128019303796356351262010715066461069190457022957355278041253185576889422313350664159680041499429890525837112729555436447818384505914980971742071013017495411122342130129334769871658913724495497840288080874417872741781782 (-370404171716250474522483/99415000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1457486130204760926028224470012573961664044990119135513152540342709592532702302744427458541347045203382900216146838491334041463394490493900687797114492722416018745873254478895645690471808845383410533632023080909785413073827245972694713359505645697 (-142920859350995356643935383/38523312500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2702198940581785102417355258126333126636724501270258953441834586066581319901238636585907679060339122684237488862049185504251143436659484512269685879051830857919136559297074682233729646543878050238152840643621579547071043560336567307843838684672129 (-229999017055730056811884101/61637300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1632869834681180990945316750330877853112157844877286850632005773823476490509065993811792644362468497911884703673505621135421958085443259997078596898985485606346210967056843427234036052138923068292281826388674524893951637926658563519229850444136723 (-577875417766400491280652999/154093250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1863505410015590546016084260554719031204299459981920742421750906366316076302622405699715927659156516444792808187931808086255426598517740014572021606168397131757601672890056137775337368947760752826338383543207504302573871701781810165877729689268353 (-1158727929142521885477/308186500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2046805402064270346215033898645858364004701134265626084328132640326835143318991291772952915310430273821383115564449438825885434574523215093087889670538537389437897972609776457782852702138526565518276661897089818907032925238046300531189048960213121 (-573863726575319733763701699/154093250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1846483401749673863108186761240739632374660761429919944123429680559057332562791651391216351082189515068012995853944497953150299195581302385692996222556964183204659305241451713739369839473825998077151677106364078386873048740402121315749707575283989 (-46457650765202368553402601/12327460000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1373169973296661903697513907239368572294600607373357083878196399228652979549247286265947722145773256618208630927607332497012066236116206594208646832997316692730719660817387109213427648544577694375848859909591834554782040072029144112804143326630166 (-1160113768656910352825313177/308186500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1306392830195409821564575770673197043313763551359426133329910453631033920433264119402445854525893089836689309647496779459170958488607320858529434571825150703955086462829190644860879296282638191612741780812266171673002699760593746257980587671834901 (-578945666770536322503531309/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 732457032289593155962025053179842513659251393944986197511191906635156371551831272286204829747226231765476316829959258696818436578809344078391267082798659560482894686524849870448484889249551989407367098621775241884125890965429189351879157616259350 (-287496789001758055184161647/77046625000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 348905392687969922519735268901430322656687248648725880025726723602319531602897387788439152348288019886072182459556430652426504224162450984360100710113269683063541247533841101660168047219737462909712901925674529061206682251817506758074402199511309 (-1159312003752500783013303153/308186500000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (19883/6400:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤988) (j : Fin n) :
    Fin 988 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough768 : ∀ j : Fin 64,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough832 : ∀ j : Fin 64,((model.core.support (supportIndex 768 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough896 : ∀ j : Fin 64,((model.core.support (supportIndex 832 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough960 : ∀ j : Fin 64,((model.core.support (supportIndex 896 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem supportThrough988 : ∀ j : Fin 28,((model.core.support (supportIndex 960 (by decide) j)).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP49807D16000N128 (49807/33807:ℚ) := by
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
  by_cases h640 : j.val<640
  · let offset : Fin 64 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough640 offset
    rwa [atIndex] at valid
  by_cases h704 : j.val<704
  · let offset : Fin 64 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough704 offset
    rwa [atIndex] at valid
  by_cases h768 : j.val<768
  · let offset : Fin 64 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough768 offset
    rwa [atIndex] at valid
  by_cases h832 : j.val<832
  · let offset : Fin 64 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough832 offset
    rwa [atIndex] at valid
  by_cases h896 : j.val<896
  · let offset : Fin 64 := ⟨j.val-832,by omega⟩
    have atIndex : supportIndex 832 (by decide) offset=j := by
      apply Fin.ext
      change 832+(j.val-832)=j.val
      omega
    have valid := supportThrough896 offset
    rwa [atIndex] at valid
  by_cases h960 : j.val<960
  · let offset : Fin 64 := ⟨j.val-896,by omega⟩
    have atIndex : supportIndex 896 (by decide) offset=j := by
      apply Fin.ext
      change 896+(j.val-896)=j.val
      omega
    have valid := supportThrough960 offset
    rwa [atIndex] at valid
  by_cases h988 : j.val<988
  · let offset : Fin 28 := ⟨j.val-960,by omega⟩
    have atIndex : supportIndex 960 (by decide) offset=j := by
      apply Fin.ext
      change 960+(j.val-960)=j.val
      omega
    have valid := supportThrough988 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3274054396125337049906359326764128093766783794602939714202572290741808712883626366595709453821521816131706768026480445747040944916259227872102267721559248190719860413505905442659551122843732386755260337906964745766214694767892722118547050851410176 (-581077695084511871260285707/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268460088297739234694524143964086891302802706458369661616289464408235678753713899894858990243122314682450149834722600140589030156400584457369917162748706569326144936762469953743451361640811951112622139586743442575428862182423395584275011440156928 (-290042411533216572605466069/77046625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3273850240277193202150283596278122277221488019357573467187245146742043072471416037846530526083202043699898170466626332859116287635069190113817998001975058131095596130278376006537904021584476257812918805603215702220620145158057811626835728508592384 (-58104146994948639220490133/15409325000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3274033532533302920935893408038037204495200915853569990137261840105882870634931697111106410176864672570821701269125126667866687614683455022197565022993588752345829267852976941144119613563665915067969968664958639281073781113432302512752594433372288 (-2905370002072535228493/770466250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269003244957773681156986693484869513222427171807294971082596718425757587602183383970852515970457158421647570469648251584086322561350662448458614540312754766105690820951117203588078502800423661740413494978669933887560503954283617099502058827096321 (-72522651616807578029541633/19261656250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3273819426757372511351033092352630239784331993431123840808196896300176238096463100200898313847171528507686712679166244464561691924622891186296263531331689419225069006624209072071869520894796087629541620611007665110670398404236489506381507184795776 (-581035996656674305114686633/154093250000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 3262148083322940068462957705929089154683295040380316786001168595448732805831889321085103923706177934813320470954690872729194933648736853236911071023056576657540274689844737441404827590223865156137849592770184587423506056829240469311408887754334466 (-57896457349121509165539867/15409325000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 988 29 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 3280513514168562492635871289199894265407966002312205058843249424472499946616234304291002533985636370050677495503196058096877185855972669203202421199384477716734056143827293025095324740968401053379878370822378309897943199931666466579264349255442690 (-582224058993949695904911003/154093250000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3274969659247043958770547136678971482745103509976316474030540078704991445819569235128352738942236485409357422439598747195151318346740494599726564729430618918033647400993712849095212637739431351273629266956267142834851389744782844191063767218159746 (-581240140596427599283345101/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268319747431472712081993485650816368162543281488544490941075402654428248224167444681739881340021698169112699177996871485837326211167199812114981867585178586080188438577030398787725914521512668965059039349054342450735408545505095761305759445790850 (-580059911046903560155120101/154093250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269800828043512945312699096664763668597658210271435195917919355365772427561746771822919766328425827861650053418268074927967558027406568281146990708192806565358716847586641620339149171850198884338308854498460554593588681631178580112509991463887107 (-580322777699433618689053569/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3265052394312429844673804051417224319494426811388235318744272315595861140680841056852613190510350918256343722503493172845292385308321240354046674172746288368249791943244224095999193354278400044254634043575747244205013994873761029192528200813715715 (-144870010741689617351412399/38523312500000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 3250778884292497616613873678768340331400938633256876091082305329046089392985692691870692880116957707253162200620762811851988997556998012589336288635274962539807992524400262752433543577141049223689096280663253681460870582483488589712407632234619139 (-576946776506878858904061633/154093250000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 988 29 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 3265570519871409653759761137620614084322268673739689575335268267642113222708838155698347414788412638972376577286993196580802323621312336202012601002208041019129663411380148794025189361488449547860704502191446354064074562443129155022975695035703426 (-72446497925599978913072883/19261656250000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 3279813659169354625323013130159021011571526392440462726072717722490090280315459960737674649628664049150542220354307316165818384813742436348107348593863390878027337316340503480292803315876214645386897509223397232856292100376371846162270903313047812 (-5820998609737058397939/1540932500000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 988 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3280765544276579695428410644240392562467592628055958737254214047466628015059574369321093748349217624559981971276111461333320056552215418711495242382031986824918096184612280856966275237308296747750965963445885040606937122960583858119325032788467972 (-23290752133351596294747/6163730000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3241575148996063970818146040409077375383141725405048122098312955434940366262245450000828945791108128290859085474316034428105395093414459175851389754612161291215615576303716941587281049943618459686844269452089253809123485719850543955330180552577153 (-575313297686088035174170101/154093250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3252145827251238137004244774942812907206842671903040715425278495961875643715658724076451600411567702524487509292778698849664839451956215111859518535225413971113432933267540162497234110089856237034107619263917042044069493021753666867776642469613831 (-288594686640918072274160187/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2536283477989946500371208502578622905980990555556810754698724108138434309849583771325054313939325585046221959260509718115017765155806251356978004341858770916635275123779320642495735692874007567403985684655920272481726803922410149320757192996065543 (-582064135243352002445972553/154093250000000000000000000:ℚ) true))))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 988 29 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3209753326414782408451399437081078794212987463434533048799820221093235449918564778022577593754778087634075008250239786151276860721794492079244653337155028061051366792213584925934813934791624703047664859791519858577915412002910391528292777687871618 (-56966556958120182488469741/15409325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3204357079453385988682504380903041352893882386436688096167059020699561304076248202773350582319842503431848729494232084132015700767747094388587657084741136894500838354818780161511035115151194578539732031925408575204400273156840969105271731491201153 (-568707849872208341642361003/154093250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3226431879843542689946335256947507181913617165756874129415026806304974430168090135420283977663873105675291828195531149331984306561260180408251507709691685930793277198095347677274763736073871776422307125671086049515826536510304185001922308288008321 (-572625666599752192748672061/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2270240511594562412108342500379072974568922794488242532548156375040624830960850000939594261733920480281872141076351172162912886622963267899417065337767008873177200032018296581955459278153198382276097857132103936633035086417408347348554981571870849 (-290412406102545083964655017/77046625000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 3268647079218104992983509577116287479755279655726222567611393957142939576887098098375782108826576811178953777957365992396080862535178433093352852438948520684806411363078532333509762957109845667673608912840126129947012024814750864162094470587949316 (-580118015884444124675586003/154093250000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 3219788453713884526198702783542368403056086923738619622890004366570179954610966333500867530977934687365338952944593096037090038521175466271830141306695973512647710044142062677145378160172651463063874884930713973416881452504384084983068493331243268 (-4464426565455139335131313/1203853515625000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 988 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3273623449645681377805814142760936253393722530267482327809927706665331357963213490618074235637543955788162609512503266860015797432182002750594905094312510807847295211080141758390384253850505494901212685772803514599258348183312887584115580529398020 (-1162002422927607422363799267/308186500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3210337793507983497737871083853774321602802641378167484454106728714884924589451347749326581569257789363649213358535661414057191516638609225531566322443302675284615880488350067494792349610567419870772569159007187584970176400435658935006395106431105 (-1139538626530208516812555869/308186500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2633346091472053906723481142611768438776029451552624371244040261581841729002661845226693992309491950275130917694329495400101802739429433095373343238999142670106699743108691419478578123805090081346730668748443489449528944137658844309588423607931143 (-18197508908099054180232279/4815414062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262889326896107546171006988325759177220350939174879662116603120666112823735453937573636873198884528553663530858922546824503381072981333862134441604169174055565162084644765994185546176707312441566863197091898717249138596448401249998678580771860609 (-579096132659124169471868637/154093250000000000000000000:ℚ) true))))

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 988 29 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3226394997388710976624200023157134894292305363710683745788718542393562379462937853254682276019281633767514796361816607202666369000601693083218874768342884216089275765439098877774689237176383799309023831599802998952999277962832183025016133765562497 (-114523824246664608624855507/30818650000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3202774155339656089599673082896711607291049447353681682222103723027760594217940233209009449663220950147808684748003417957256771771616267479029499849959038187210190055318353520773803914643841143164425920390209323593921094962566442770878058572284033 (-35526681914226852150759879/9630828125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2208311666159298932112624853588322346129914297007798112386342612984681121423673886165929165833253623412660552875098663625308389406723718168585197294113561611520566366682550232426848813058116106815153892550358236302561679474324788452445965728997505 (-29031454345480535793519321/7704662500000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 988 29 4 :=
  .split 1 true packedTree18 packedTree25

private theorem packedTree26OK : packedTree26.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 988 29 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3246539329459755057879800150444342917583830415007439729259379281225004903796855356088145940627586489241819072849964212416607012302147585389355709673720897291691141264948163984953644757786576418215005250505855811259963792193841460601149743655231748 (-576194364118421867390586117/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3166227002655423539843664878573609893469095798484406112939243680436877338734251077483335397459638785408284511396752910012491893752275711282301992006319206701399109191432464774214667047449380207746487068744422951470798097040003971595037108972687489 (-1123881144601289954212088391/308186500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3194967421160773593522730633638967838534559638044092643066023855694526665462825676091567384971168979938495215805365684011897277833865975421924258246653970490231493905984736301287514276174507341420797053729558693860554746717021708017617546704576641 (-11340827462928555892293/3081865000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3211010273182311749769532721251504205020763742902879330369376236847156381275506946580340304513820611970482075329444222435565737103638673758937449685094191265400919343018246990360480508847404505575646329278194671465675065262441174260874565744009476 (-569888659127100370359005529/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2893980985599196227925442184592957325469016120486105122105330572269364494416886284086370661402144180279019956870432266378527177988455504704994778177251240354541419210922405822260972901947030255386808963084455584480239842797516005078049390022828292 (-143138296078994659760991633/38523312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3162142948003010584224062835450181378393963353826777686804198183427716505287076136608666685452708366226828386371088088194265867394194139398408637055428739225691121595792398260331012072972941362464895380366488772643305526804023600448653872726691969 (-565536608530782367208193111/154093250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3227108943777794234654238508415948015422879393000043958998063046881926862906011609005104805646873129099266958038628345892181833372894443007016296903598270253460451900167259700246326906589909213814309058356429075338769407635818650824133879815307393 (-1159309356054488844813652899/308186500000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 988 29 4 :=
  .split 2 false packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree26 packedTree29

private theorem packedTree30OK : packedTree30.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3280405810107312130349344175708985947681346227767073169288992450666740160500712762619918488747423657970455904970650151304675761027209802910907588594365657273137529927367593923541477888367081187842417716476739177474043161310054940929160479715303685 (-582204947471454155190680529/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3197582116320266417560206280370674999916164911213081587205419490717277994602825443736463122515897542523090758030641903595445152708467909618627295701286811771237447597106286815481256011554812492400841655979256464811527298115741579439151324918391045 (-567505450689569054205369471/154093250000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279940481678236323111766032252854350782298562502594961008290609296401780589091358497589746335812354562797595285399911027291685405540501179260047761051663158115847535434189960123387637615494122459984481362101824725971806775090695279052926406041864 (-116424473162048698659690507/30818650000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3130644680403311698619531433605082209872967378477770557396483547930287095007746733072682234864759164112875816888548375739502876856257589051069910209453633756301896948446961757866584701795138837841025487456406067857427502076397509013520239375855745 (-578104412294318839891947519/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1378220577478665995015238929177052919097456359229112181822519992500037360138187582507684417398913593665519632491443741010028875071140544040754400843851957953165276818204352673137274591234173754795376557640016883844059863403446027215309888243417353 (-232955537949342245811207513/61637300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2901367660915738632080952428548371900188812627694177035010158847976176765895762952507779757904589458233785186204164079566774551053222652307531401864069595690117951738275537371782336730109895693735482702149885201677664397088110431654486169737175301 (-18192819821115407313890373/4815414062500000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 988 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3232801578771345449645116627865304498568493372336023157041949944034790632853363870865071840728116154581091029002965281708638179056898518159192406923342603213464077612197669244516775351755124885456434813312680173562911747446547803158367723305201793 (-573756157892169479564370831/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260894704985009762475127149932836680007920938262862736081830059295356058281819583395108076581747093181361714477994971085441214856820212612961223347542226643870426710103087240255257815049778386926469014281493238832169945408691819352421423670776077 (-1157484241931828414492480091/308186500000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 988 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2786301955450414485760558837667828213645816980697642475894594394749168486519237334974746048558062455142592363733760418917204418091767441607038421693044338509973243291939568735207996621411002335898798585539276108158372966505683160908629068716368147 (-577253998238960792633882043/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2396614231848521038114293966781775592791278685389094074136601493420609281294971384909926718034640320220812226177122756293523922284712597077812299582541498208783490852491065406087325498177316959196531411922043644438185497632643571363031590952358017 (-286739727251573041080086991/77046625000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1645195138421731434208218105271004744824835887873290902122831804323609306039221202002666922022972381525071668977483546830893166027455107218254056963941730514108657448330792598645801304476259091459429639045608537896598171986361033259944947285864725 (-581579895505373685462530499/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1329909224049637739911054535907118501067703972924987460467214613629544868569993103389524449634379819318716248604136123561818728905121961936505747741920475478642791966041168669686795834925743307257081715488116070198962699132666108941642261400461590 (-290364811300460739540638223/77046625000000000000000000:ℚ) true)))

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 988 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3243177373885945902953694672477354986955809393175509323740593955788567235336171658585075472241532339025507414703770982705247764924997144053845230103187285531062275695432129483443056507424664551815088175577297330002699393956855360794481950263591184 (-115119532113798686497505853/30818650000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3196872363487135846007907312737937212222595896364447676654694048001332530179508128095290839488507730358300045167518929678614976856252338291705366614929659603783024452941974728599265141440364889995434433337860287826044786276419058207787731687112833 (-567379463603207680913764953/154093250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3109853993730112375301282880261516904589877974849629178513854305870354115657686935298943955206823809519323992353806043346671750471188353891524501282733107462341625179990815040144368844284235445207536142949055228668375774178612347546752083865284737 (-577050455011067190484937319/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2524642948075334493555635187260040406243395900724767110553154954437617649428668371624676242304279501857157085696379528981000892857950353415927358459752751165496392917320058881626261326593864869368266100546958325438674795239930247209224658891513985 (-1153021109948353260160605693/308186500000000000000000000:ℚ) true))))

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree33 packedTree38

private theorem packedTree39OK : packedTree39.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 2594720159241440721707930664106823523854032364522315473901139585379036646094202164956781762567619600994426163941695569653528214972969008918700929356689884811871214000981186319563168726965079258535425106308807056962083320379621317850128656763134213 (-144993531735275276827772883/38523312500000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 988 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3264925832272862282443603602663422503309040784325416705777097073009301109491031817540774950376040080199278671888935459887349951330088560162483447347486442381674941257669616563157896895037183780751362552123168158667764286754112634342822136281022725 (-72432198654736100323589673/19261656250000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3240700753509689636251742462343190046659876320796655263091818351201957688224495443850006693891452414295925216196932747040130293771936841874740984237824328708062791857107328801918216108374765817010880448461031359800193313642751306016085430988423298 (-575158103100578575336893111/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1897919866005487281939017471054237339809706665301577303991635770525485522818638691128925558838215569878815791504853294470147497877993385953084137291369897505972726316568926185234960907259873315349812240157575292713657882253048457506719534865428610 (-230909877506628352852489347/61637300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2210935868448744973975611475625643462570297582653624314027869898454241553744063640104182755550860596495397653813979497179213342562857953977993423473518772049661338599595062924656481656006584740259830939095310548719648175089584094205181546726568207 (-580342551039166229697956889/154093250000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 3271969547643944577064799211681889524852816764533633912487042628640889464128877154314734123798390910017407358343870187193924218085975492196211364344056303475918953218639618201012289426083663172857125329347606448757512850723256309431028663413494021 (-580707675196447442392816083/154093250000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree40 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 988 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3262273056499694202794807121827650212734237901029162442612763889746712256049201665751203717792672670915850038695675891926562078475323823558532949480466603257132470189502638143403536617947555144602003530213829555162518777700999113607911977682743568 (-231594699727933203884143599/61637300000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2670768655472984460670308154017446387840863059340712677116798486371447008434576706845510998684673100945118489156087359325717134768515044539714677414209202578702045954972883950622994206927205432960060150984085024534262644892895366777285440775233804 (-1161256998497796691587833583/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1651744456988320108556079048086340652514005090090281814776562565905912903332692773622042543422243630596454958236439991744802738453418421288814092380291249845901905764543716970003395410613702771694935398192419144156905992726353075773051587057676557 (-582277190303565541195929093/154093250000000000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 988 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3196345746628526608024907225364781498319240331236934830906272676914671151491851384988231065845968037187269730602093225993791716238060014376161706909767607088583311412683176693110413443296122350181465478471726478854746917526764052542776072692113680 (-567286006651774170473550273/154093250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3167635724892095522217305213394646431532861541642055912080677373182855067460416823202531908326966989080565823461916730419404702913070375311911796707263403944966396470627766902839162167155893728188967626114089769294445841117529915075486056029794433 (-140547640937304319077310383/38523312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3188159690987980085157090240810189985337461970230187976785064261362333706349252706145468235009975864400305423235444565184219602402241680695138460153698226188340148621747505141964833046174537699699639861962535722534182018867837077905648984145211521 (-578610265720912996858293501/154093250000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree44 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 988 29 4 :=
  .split 1 true packedTree39 packedTree48

private theorem packedTree49OK : packedTree49.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3257118707390009356031558566264820067530197651550610336685186168437996776185851608266408756424655217035207317917338971441014076248169661199256091242436980635279974721094762079831829457478949312596971106274969407614605841963373972347270966255050883 (-578071964966995390319898393/154093250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3256352276434198223818031508099125909113045145857010268668060180472134490893737259711447375499833243954735710340042871168030898861818084434597165429925042360442165523304175461560720184703160818325021300468287738421624675001160769535133523093786755 (-144483985926969568288058367/38523312500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3240581119953869119731591019942213433256235470571171206719676724613589112744224485811260002239002091041387612258508376150936535198436125544317010580721342488100525062150578495726147795462323698876879618229207980951032324070336048065397164671635587 (-143784219307927858884159273/38523312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2741680827071356836569458950945650049306707299156098064325789686131609296828912213313944595852200193911564801874317707554531688780498990673699625254953787477723555309811941914043269982013837191438009386969778076428728347375684532052036729210839322 (-1154808129321900982320820839/308186500000000000000000000:ℚ) true))))

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 988 29 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2970354677768999502461302503646547840488387455145358407723687543838156827325099993912902542810921822820928777657859625573445093303610696579578142040381626550556204560150365210755675220495040494483899334771818648638179734313572431078308375944622211 (-57723328205018930137597959/15409325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1880814012667463890300384707663780058636260120768021922763777176414645214545844926330158267684968596777481172545114998247918695552693465673902598735014194606984135487564393792403589085669651681358839757735386528525630598436118104234661359560626456 (-18191262376769165217254457/4815414062500000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2019219956590103514844250360553073497690269297258514769296582533033497169910489852007516977976616857185538054903260983408646262506081249811451830782990830857731028886363160731978664369187206732821713557738637434723053215753786250599511988049080599 (-290425321819793167561923219/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1069442801474651300906297069101960395274474251366942168965312072532786556534523009461257635424238585019547793997172149412431234914948409884769178592054512657571219340963989849944449743028599050154296790658708077616433719028449841305712661947490584 (-290128110174641781636740703/77046625000000000000000000:ℚ) true)))

private theorem packedTree51OK : packedTree51.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2958617305363523185383513879491803350450501080914165572197110298187324351502171717282933593914125424309614306825079602790483788171593407562425273097870835214735677123447559703674928604989041189033065599102415757749147597184448606311393195765182745 (-58241111165013782520679491/15409325000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1943000253878609176205498897609337398500283853761886928865565150882433450324748995945208928976233427515326374058218394813974377420168489046013131213168463707898791002217015562340753890838738261984239334523276626095787284940316263866413542153437465 (-1164017508042266812443841911/308186500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2647945787213638693049314338870064135836408287913939584570556265253304003393334445603227616090403633068734084112300882510646580118695058743174610137794568177502717318246457390086988572121087988716088871951331358534253394977761725460744376098197785 (-1156297090206619354671045573/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2037446270775233656373632651959276231931175706905195975182502986759932079296962708689827088728076572338335921243512152865368672261549931745485462311380134816926395395886148129589791890970479226033889709108397621792140462440128187161549655688884505 (-289548621138375178202246373/77046625000000000000000000:ℚ) true))))

private theorem packedTree52OK : packedTree52.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 988 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1580858801166090065173716950856172431509934223226454715196650559106440815167097156620264079345802565645300259671546998785263482610863970674548525901998385250413929458974270757626318071576084431996650220809904226451817724942786276444500918518620442 (-58055387895328272678367971/15409325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 990050582521263270843204663609652413134705485761920412130061235099326418699830910979406887098278644095569934049105961843382320107699705193705539013515230395712515392049634170919155137230542167109348241827052942410202587293534903377148560755417370 (-289549453658039830761924993/77046625000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2111172448652006757737649884195747208463047787649740348916523854192820036700038315436847886604795634964046260903576141112531598048945840904198164919955242586740871850855723795450463445544891446641449958046517774023880598364297162904240574862819610 (-144448284342461811148531773/38523312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1149508698261210795231188059415003042912972861177817491680061438320885026615236083837961522457905526862082401663328480334367929787802046727772065394389052803749600969553400810906511178961927610729129894513505809748777932956225894294154243864940826 (-1153841778404375813207845659/308186500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1868016582248747230111651027769633224557436785220376359618192288760258580317250949437356184911575132811153730488306802212290403519676201351858150507642679569505505404424815340757488106617897482816814420606371649586535175635769342737048236396699930 (-580243061414138391595067379/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1084643061313028554487497957324799194357101466850642252350945232442847358291934202388479660640723485975790810570506029144594614088692367552198895137431650132979492790813369770538237013613506921570379145104167743282331383622063050343554854438826266 (-1157696162452247190672179187/308186500000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 988 29 4 :=
  .split 1 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree52 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree51 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree50 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3084707088018525702364230583537842562289243018095740479702579581289738720534385000333975573744157929698551036369257368397451972488558117568794164349090032297303291264707484828179339620559379905140755906408914167154087513068791891246271388372377861 (-577633815450650660438052939/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2682171481091836294779853307899157839374651996645694977099124746525753822495239093806761397947775122881186718550623347763273472756691404767257075301833768830346399566646598045510536069568544249022575138499534320704512237299972715306733439479390469 (-3640260855521018552512821/963082812500000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2452890788986938474397556492258627826187058154814873288710837646013938971063424750175526810724899645205511483690564623528705539951689943558638517019364275184878744855983197629459491138707641628627568602848209498651603334982565426139778653451657486 (-579914525107014852439864953/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2336256563360936363090788432732238540413621934044458693883779094020975957784372437550204105316823310364703822895845569445334643713279145512989691778545176436884896846123221795140152210688499489842352920229356922276438344985275870421731500626600067 (-7279528323927237413654493/1926165625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1928851274237597085868079293965919014861297102746912108104678866419388673271004602011724255631535625479010391631945916945221698260459424812930478766722505341365477685339120956432617450772377329606475909563914533302799932291917059754949050482499854 (-569536257296702373292440357/154093250000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 988 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2449834858809894836689227459730429608827537192600989314971229959605096612472605117075918770900385032657163257227204974822683413095539386525978912221902181334054946397669942596278458945463730602951805378043990849427887756451927538155740397790318721 (-23059872561608649259941/6163730000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1850354991582833350102144253504500411804883645244082480415014407771016564799182862820403207843091627054511950394081831208344488242435918535343099167362421162632402940040025318392038536675003971777196455400010014515822484906505828685898152311726362 (-578687483071874418148890489/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1354179650520339584494100860352102598605453169925773187139534983638529212569257626401133837382936796838189441412770406963055950175485112240967724017524579473821639750576223626620736056443185098333649432104521195745831518642109219735847197811278106 (-291171199863896408673703929/77046625000000000000000000:ℚ) true)))

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree58 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3247642937942259466203718388165404201990751413007101191599954440671473820529457920607196639300346313257296688156287501696238648453044318855325275139805134972896213526049444468356281142691468093670892181913453108113947360823426880372652415420485763 (-28819511067237037842080799/7704662500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3262354843864222066109487287977163050035326621521964324485370169781468495063182208900640751230420408337019680849512715532949513574151282127843554307711112383657064797585164866976760517789276517808063013967510156005167975539620078906070609390252303 (-289500631790825350831722609/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3047623055984721362921189976640894460452905262729746824716822086693946240270891417614031094370980013876138777641148954787537723331806444166890761234345528828726167251911119747350312386266643136808283277141291972373523368667154376110106231814205571 (-290833222765731203919756141/77046625000000000000000000:ℚ) true)))

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3252363970301532397330271524495116067591135832905688656330030727549603096282077639780975261710523200753296688615500911764508594161611350530914363986563404912793058229673980823686849224696019265834923642355028316191794560954493828331907124065296648 (-577228097610425816931173421/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3205993530011099137928986906499411062504956805537469358473641106097944960833688534441420573084114366203396681106560331807270707286872763522736398818333136132147754400424447037018152273715577946039591047934867692874295145612565465853423310577447176 (-1162246536006473792043727983/308186500000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2100882634457886828035595654738018560781503167708198857934625854661867801125247215551811113042514863370488184666937927023591001080045684844385731440340535854042793278894944980807737700013671549516766159395628482283270395009871956350717525134262536 (-29080686911939428242795957/7704662500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393813483458191965579340074093868947006370984866864169379859593229963808470764267868526160964895743375183233139390571035280885979986196409083793813412070168399939237009206323867172531364697511063528449108026238808443829961852933570472874572050696 (-576915053939410649532938763/154093250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2885316291547639358365922461894948562833222241862939208397342672159497160486530217500631212611892868882881111995626733360939526570155626282363694509814614556856604517338731357423663802935885561576504052713651104656903261584099577147260759998259464 (-579269162213541398628431889/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2246075861712188427655861429457066021939578311987029433361288451139169633995930029676391835330777601771943555086395716949088872489783653054802574883263318089063274933836048464511483902016313131363918178454915385492111821180352513330871167838564616 (-582099293173750988645759301/154093250000000000000000000:ℚ) true)))

private theorem packedTree67OK : packedTree67.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 988 29 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1805746964810259916896561274800172300631948632798388058590040534822082453414842779299179976783106935029989687364811651248035033653091986130882311001386876257334045800079402159012139524852277996791960778363054932328295309403888972341558161531650313 (-581939050904983653036090069/154093250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2249702949000498305151100374329752008342410547514243495978905427125854303770596907931807035487235355483290765409244421284546270426074235015382570953741450527119935932921951038420033535541368216482437162192497778751164613022591344382686579418607881 (-1163511943174598676512386047/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1533239228187541766002341497475526448773656141358604102505668105789751562944818962171550327248550165374675383035002790160792368750610321594789683249646363186004434548200487284890685936429644926723664318022502390957138900364285252294313150376796425 (-581940177034867404007628109/154093250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2011584272609583201236362288373607063080007156379233234751895007408623705653304675452573435609377502229710074521532373912059219844208766734254185071861619240005663508602817200405712050273866770500676303699678149074148659480627960040098218037416201 (-1160684956420838888852259909/308186500000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree65 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2598179113587702525374713557160134260075575865066959797542800891338393712817562265672124952974386397829049578829581197098786875279543488669533286351315804972715280744058194839899089385155322824009088603933026874105853999297895578094307325547270275 (-573158186851234629716084643/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2562183296299958130964295532814300961490434966131645381974880923876971195672761261632737898664994288971073117125050823623992591534541458176441905946336228616728830400783145533679799054762596109617193891958266712038388665624927932360429811183108227 (-582403851237614578672222449/154093250000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3169423664402705568852337803526181530391165057910524302771479357920932695511430155457138663049377498656987301943478862558434754401549297147323887144983348532968787221967699953863156003046645587817997288788140918268183908613792733256656946132889729 (-571935634870866104571469257/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1870840330079483522338784752122451732632476753224874672000299652914266308927983508016776688075165163316376944835895067506827105506731644026234442828374777059304272169291794900345918168402247114579245721749842215584907465000794956195462377200828696 (-58119479473383015906834243/15409325000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1941616250179815907672150866813465905570271162443875374057356615479964057375774638239816643312624334915021405627459105874626505421781551016174451121809413578871068076938491352211255815324086441402919425569052538294798816631726813840112168692031758 (-57259517010420209199405531/15409325000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2319645497531377155545713787260206122870858326172363402814287156772510282032095712706252719532419047254169504998199544362460850284756457653320447090667709794227680034239486862647725019165758756238409869516844086589982490649670309205562866660364419 (-1154990172710954547731187537/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1473457509446596728638304819890022684507849701966523106308934849240895168464048551075607832217640859591205719415610234591309267271000260620816674218549168543268708658429638177275301623631110594682595066599738457476860642791374112154201750844670232 (-290220243617966993760966513/77046625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1517667044216011771420489422119780286854162818277120195554715506181428721328111255892202432226660614569476963584617720033648197847020136736995595703539135071134726626040629269620765984345210745113847065287132241843013087956656877950119821190570254 (-37261952018907339028402737/9941500000000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2434126944278951815996911875307113719175010188225360293178070048477550236023758098524467244697854044470875125442803215256864117101168627067430897922666507062440414595284672405611316605028217796708054593698605678837330119507019486910142968386158873 (-232910825594378809671893367/61637300000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1884508561508044109144109792927881961823971904755650958356098810554441960276188265818035744685816198547869636901879952591484908078522413192952562431167309083987565990566857099814522501563822611225576481364743129514871614440515407734898831100608794 (-232844265599785103513829711/61637300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1386790929544770031543241447686086674060866544717817753103520945635088549528473654398586980359756154208310053606132728146054538851395860351344577758824102733525398594086946143541085488643297119591092781416704462566007796821375393982538893939421466 (-18756724608572223612476637/4970750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1475752869227389974871644642891440470144367536976341531878774883198686192474623347641340755898901240402997052216597675367219799597970811496156999180727954017815994812925386003717043071321871492114798703671940304143288816539679432741281790170439951 (-581050528256021382785863587/154093250000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree72 packedTree77

private theorem packedTree78OK : packedTree78.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree71 packedTree78

private theorem packedTree79OK : packedTree79.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 988 29 4 :=
  .split 1 true packedTree64 packedTree79

private theorem packedTree80OK : packedTree80.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3192351788311750667568072753496161093591132479156278302041682113715532856133618150837665575651682604686499460393365457130469644887628526512683429826276997048666834366818929305325411123361504704140828288029348729686899173305862563149869817922826515 (-1161059274932928722700250149/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1915494199451283542034763126124880520562129283798388701966546135211807466168805669765852830377713661415397414576790493892594490627897141206745608704537664001911274074955555689096179962210659661830504924341286725808669132103357749359206498476109953 (-115244408217724357352482023/30818650000000000000000000:ℚ) true))

private theorem packedTree81OK : packedTree81.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3272926043058023602246556312339271581684778576172875159858479726228399849999627151931590141652463870889002918246500403748595061750364397257004420599221203089493902089610072466551096887263975121718761031188912394954741004152330852005508654475616385 (-145219361351592389174054817/38523312500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2434424400235293697931962981882774286475841004381352827591227333282642934329851814355765019199967705535118729365876089763192864237387152582960882651340653205726464720955462643149291336847567407395686506519555664529843179383522638309321291818504467 (-23172422361211961251191/6163730000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2027511554396595197099105545603504330533711661539431772453680961255004216517651564168697814460501930939600974373324540515467414202351535469772578012116091202681065016557291665070288219653561311286187283064003882090724156768274143493497393565651073 (-22991186402683413873297/6163730000000000000000:ℚ) true)))

private theorem packedTree82OK : packedTree82.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree81 packedTree82

private theorem packedTree83OK : packedTree83.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1921174514246293297568940411236732613387525375550479143802474631950496110709885350793588614413504638376024376007634273044568727251207351819092843827916597708682826582887996110397220151245920897377599024142174281002616521183712048661159743494705429 (-231886027952278108965429381/61637300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1230723004252245735419095643596842761413954269678235228446224026527395808931247811585469836153771995873229009976349590725748716553159623287746054355505632109921075319896965842613546648562519883408139883743504273024322125415777631592251316727206166 (-1159362207325910588656659897/308186500000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3248840107002274744178768162079029254289368719341000741288375798654592295808882366273086295370988090903793702150960143497937245460043122012837969702889891758744884018246713500181546316951148876795048637365675350652581758210561207482472066297798933 (-2883013373140621476291/770466250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1802367010806868131182985866321810908857999333761356261959627260524310102115394521389686181525740962636463215023203899273876949577838754155244946174921487688376615095157747737046967170558796695106488557891909163489252298950644032493165152097399061 (-579555149038674896513827263/154093250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2632519778621004961839616780288832690460771629049127414503346895222416471517149542190370764695348245355707145900978701318985384735918088794455862641904855323683582146595274926514745651270597932780838576064945475000687970364608307828943295942635798 (-1159894088411785566501781323/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1136056604269228744396737542715955188278622413415721552646823736755297822898657380462393872132466416952363961665448237210018423475531961771796547149336723663240251357559598225992688306984437278987038314627293992148894473985052537871026734420021526 (-1159246808540940841358509473/308186500000000000000000000:ℚ) true)))

private theorem packedTree85OK : packedTree85.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree84 packedTree85

private theorem packedTree86OK : packedTree86.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree83 packedTree86

private theorem packedTree87OK : packedTree87.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 988 29 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2447436952260264912167570987166605842417075454485225488877849462898932876166497752180072451501855927981389430194839844977495271783597560957619258190380957081361709928457344093085107386316336899481975064357935127420231871452080659739832909791904019 (-290174559681800132716832151/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1570713781863503285746476665587837514370368584764143089431295712814394411547222113526742246054547592675940361130103320782705158157215169621426683794292106187285838549442891706115080230766761058497025574065872318682681209980173886467747505332257043 (-145170082950756700937499771/38523312500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2850562339854155873941797114130257064763044187460830153684891340220374115030125621250996132195218867251143814605414772384938561936923413335514969202997678849259897868234564374029345241980119955550890842795766094851968600327778674430875437220069651 (-72266456251930305480753039/19261656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1506007213525248888089702476905948804785816807073370735928638434576162249516017289676711732799285255153950471165243637199966446511106421185144639600560861190224951267849435386327418715794973932759541761556676260760909640505602588818541041244430611 (-72473866367512756147345329/19261656250000000000000000:ℚ) true)))

private theorem packedTree88OK : packedTree88.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree89 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 1076004856990683577382398854476939759442484351721019481590019834305327973182605384753874481652012237175286518104161188591113436758911557668518270411538941636937038210256437631087686043528606406261421106821382906628476576660570195584873346334830722 (-28915339837604834197730769/7704662500000000000000000:ℚ) true)

private theorem packedTree89OK : packedTree89.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree90 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree88 packedTree89

private theorem packedTree90OK : packedTree90.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree88OK,packedTree89OK⟩

private def packedTree91 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2253850948869445777687797513673440164680718205784391842380029138570739676112131242161871102332455552506347267795676870328694944343478059870900221118888201552059915986228780938205167540232282199297500027574835016840672548546906490673091182605484307 (-145397529608444840774758329/38523312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1523348400888276233836070648948569248327650689468554200192625722613432207529936525569810846962489494877618777329144942090257974302877560409571860111803532375485087373525805763923948664881076877670531385716487368445350903215499786858734612604322067 (-72698486006448948133563699/19261656250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1011697874626705708244878657637008906140090641145602578695990648542250652311458368041416339843105034651617772674114129199285130070456919169824281520400087677692886500042967470892679967048524209175794246239104576617654188881207477034280824361660545 (-1162524199454203059250645797/308186500000000000000000000:ℚ) true))

private theorem packedTree91OK : packedTree91.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree92 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree90 packedTree91

private theorem packedTree92OK : packedTree92.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree90OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2028875449864364630832516857135897492653597652828073483475568141195410840475461602392884581730076652875859477296875345755617544827269450366502822951405543883031664238777175160226224690168402911639789679287823727948946356958034220339070918156874005 (-1159009976082471460025377671/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1200541382986795825504839882957981649811908464102346339870065244201448072914131755939071901777832952826118405362450802393155053572983617205710504545593753604520118770951344792836421250719805588177033462999235847664284203369335962484063644532052245 (-1155390715477772426480528643/308186500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1216828529177732735999337169686748707055203368436012004872752621690845643963896236831376728167505974200780203129009885420438166088294805018798470211261486899305754568728539923890856526125718448802114854789650319523667634672387646447146791523406101 (-1158494364234881157529610457/308186500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 838795218504875955197028313983469981260223038640338385809977836271244268191343066881847269297326629892391020644045592542103733839628672562735016354912941806393088782220861856725627410982014455039766913814601127606508408626212083897390840611938582 (-579674224163702226023819973/154093250000000000000000000:ℚ) true))

private theorem packedTree93OK : packedTree93.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1706644277521798632373181009535517813310536600424462746822223006186540165044818354063085074227825591359343486297869083237294745192664828041797472008916298204946802479123260712543590483861060344484274401725923320297559296043224398012962178570334485 (-1164399758315345143529331957/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1704794398408370516611184081236848507748863371772983718432721949658349107401501577630510352165412386254066311023412404527354210026434465590336092105525867622693551098009584109569584362072825263307708853542929171076948352342144827037124937690239253 (-1162306134729127761347624361/308186500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1006732443910308803550426505246134082486966132753920509467720333210836793845839691458807188194083533387844382066923330310840287873571533406489136453602932566235573329777052238552105059736435887866920868047938606149419371229626121142803166093033749 (-290494494419292420422509329/77046625000000000000000000:ℚ) true))

private theorem packedTree94OK : packedTree94.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree95 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 884185929518440431766874527236748979314601779008779058845287453712778420766177634376349493659750415721972386620715045734831937149902449480301100531323169563911837729357090296121817975277274859659921243361158710245123444612323492686780559799734550 (-1164100043762651920984917243/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 606462294887190599768490690606749977277216579632678848750181188071980683079918010096477621882011987585427600523412653926772998220417916271266474215370100991430214827495987295133914158906116486283963496473045949592191787748075821768708186400624918 (-230805715610663842737763149/61637300000000000000000000:ℚ) true))

private theorem packedTree95OK : packedTree95.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree96 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree94 packedTree95

private theorem packedTree96OK : packedTree96.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree94OK,packedTree95OK⟩

private def packedTree97 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree93 packedTree96

private theorem packedTree97OK : packedTree97.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree93OK,packedTree96OK⟩

private def packedTree98 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree92 packedTree97

private theorem packedTree98OK : packedTree98.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree87 packedTree98

private theorem packedTree99OK : packedTree99.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree87OK,packedTree98OK⟩

private def packedTree100 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2750110681989605831629950879487131192441610864174291389942473900714504226127925762530586858209494973510371435231761172122347407507775417230142012393817796101215257749603192529343450025343935682464609901745708488430950214198555915578337650897445132 (-116308376583222057016911903/30818650000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3253949994000096941491352700999972432483423861134778596813871246646922141724528865536415761089195045870499597341066912491319871142829024729897519982712649500664485503150524041567347096629846540491746487474445275881213474828073585722736169444683905 (-231003833034820992074130351/61637300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2931698426910261822675758575590979151596033669160593060874950341022764910513483956107085758730777376980232801726133130713266793436736049652985275613927117361758347955485316036982541706659814006122596266248741671955542294481961414069284598753136908 (-1164840439520637297179763039/308186500000000000000000000:ℚ) true)))

private theorem packedTree100OK : packedTree100.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree101 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2540305228382503111236073762518256782583301937622440273566605622992621054187189566580422799261907472216075819892074097428359535628759698377042624150803518309866250721215736784664292678850042277283209853214173628580349158685552209882051206389289229 (-143978297387142630152335383/38523312500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2328873795084100757007966982977217409883334493631258333934691279987026250015244675724788023485485515460893929400475203588363040638988729137906469452548036692247136816867103779758513762248534382411920673930960631737975170995797624786285014518046997 (-578621215763300685013297143/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2421051046116868779010300360891071135490096110577859953536365192832405289916017745515374385409554730790187386006566472075607085593151486919559459427052992092843381571268889864411703462522698308745226123525042097007858436604316677979713507383165206 (-11612778384767870723457/3081865000000000000000:ℚ) true)))

private theorem packedTree101OK : packedTree101.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree102 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree100 packedTree101

private theorem packedTree102OK : packedTree102.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree100OK,packedTree101OK⟩

private def packedTree103 : ClippedChartTree 988 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2039194436621628386174924064495451391837127412932562979972053594548478544189155148057932437040717437115957160980485148978635107714272936523468151495003558223574374118117872896478381105928438513952588770887843980471364903883420553458041163344769299 (-18195258415089888976567359/4815414062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1268469592079523958388183247257707531742254354591885519442322285232335956973925136711550307960639246405516084878285042106849020262788665171644396103618445623978453611007108311916952799494981646018372067203402760495220047661682312846818615751090306 (-35714149278599253870081297/9630828125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1527323423085939855279703325231145831055326039215023678711832481157358976176690057299438462709213650210662800967972503838259112386438706805726658500072258983231672417262994404243270661549982751540757973178431354107590473620370989747641143609426189 (-144895441447056173296228761/38523312500000000000000000:ℚ) true))

private theorem packedTree103OK : packedTree103.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree104 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2346870427428335666107419983928528210205482202747336121103422072743190066045307096174122120399397904878929179493107079777251863843163725504005895369993758559001047155885248692297453467669253324089655491935238944314979178621554769384150315675119891 (-289877141757409200177857727/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1751393947507208340334954108991619443667567314402644676135806211614727357526947844818027203660446669491646262986609506069550046847254621604099062691313496920930715820318155756055924938717163251399940201952418218306733444301462597140945328744812819 (-23213778245498746273401/6163730000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1428078936303054175329603663394514368177171806011932268091270204063328342237158869815271337168501306138750420175910659267440574302448933661220467786263060832556722967243981073953061000226719901377832634540576558783076561152267010213167872755257473 (-231991827427899230540730351/61637300000000000000000000:ℚ) true))

private theorem packedTree104OK : packedTree104.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree105 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1428834531735411700155678317043696068717955185549580180495913125605797816144328595463855030716185463496659333566520682102729399943427481047968751854498741820709331410798360862409823652818385509546348140077605865015671803343401180358213832273654037 (-291014218664189338154891091/77046625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1394909132929076089066220081096180977768974223768558239100337571245462821191960755308360920435275061074801469699348993787728691776329320569226770508779611559714806784015644520531687317080275035434702665213811163811882385895178826749746387868840213 (-1157252028616711129782364809/308186500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1072370997500214997897509192379340814057436125000870175611766886865572623854655584713704777274358380622333744390664207252359367801931885588514388333414715689724968193212053924312476257881796707076943297105791750288924555233188529754285234706710806 (-582416661790246557824414493/154093250000000000000000000:ℚ) true))

private theorem packedTree105OK : packedTree105.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree106 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree104 packedTree105

private theorem packedTree106OK : packedTree106.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree104OK,packedTree105OK⟩

private def packedTree107 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree103 packedTree106

private theorem packedTree107OK : packedTree107.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree103OK,packedTree106OK⟩

private def packedTree108 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree102 packedTree107

private theorem packedTree108OK : packedTree108.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree102OK,packedTree107OK⟩

private def packedTree109 : ClippedChartTree 988 29 4 :=
  .split 1 true packedTree99 packedTree108

private theorem packedTree109OK : packedTree109.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree99OK,packedTree108OK⟩

private def packedTree110 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3083104732893986643897682985949572730485679310746838493596719388021130054569168269132395743913564845062327367601982325710272219450162584861577436555555335062507482289438576738485569854599709302526749815275325495925439368795236350502620014094209153 (-115426817164798489902900789/30818650000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2742421523658965323452175585224863662341380998845536268707448118896217142424325900311186890942477529072137925711012152869911662422056888919278015284044282587458789380900077796344361981934477028039602276725411136338710470223479769784039561279774995 (-71935296285527436724221507/19261656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2122318451527467894340042507468871132876230348021755064592072596381080561845920473335980554258453299780376316870313017862020884394329994219693311459412495049494831271139738828752496974750729564514592118635438576466914835009243251620962952119353473 (-57110736227657438217758811/15409325000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2388441720612291808698327114414071433010128780855667664028395261002872980800431091256046273143783666423381485716884560414204668730383170860943911305442517291763304699192351333285755754155816351583501185262560622133982535648210457701997464268251404 (-145203924495045550472696931/38523312500000000000000000:ℚ) true))

private theorem packedTree110OK : packedTree110.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree111 : ClippedChartTree 988 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2810412479809384144554096639819466668011945269628290688192631782360741219346267392873007929272976005118521798009166431997860203608980259202266129363097323128055419347143937107762840278852243888194060964882209691721245403514282509393190649330188417 (-1152393741762250197350719521/308186500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2162495452474735944426230568493954775242035410617258843903559663873435871545978518204111244668473920698556931421952726157749471841907442063807066318423960425757031978585807206297892352839668274698055961962389694256126186701968228292083179147297045 (-3623911192375692022755267/963082812500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2204045491362687052167146507156673853713250219970333190158520525018145484211097642582997762007666157415624686986739879106829000192740934913619976315049719426444401405751144553357032697771176862349906884043284355995138436276290106710366510557602070 (-578454508652395729731278763/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 565345442514994061787730797254659309128293382965347117311445894199420005167798106494322897736953165521628424436336628230960818648430919751994140178756011520881906181282291371289219388913801961848225870933902834028713699140886178916219513099518230 (-1157010186905802968420638977/308186500000000000000000000:ℚ) true)))

private theorem packedTree111OK : packedTree111.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree112 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 2157062270964645614903286878076728461035774168215332518360473226629796673284083598201974848491980559239065568885454252943359421946839165659873984990671524983205696551635271834844140411705022086162850417773369620618914588090796485898117647737573505 (-581754080195746685684381889/154093250000000000000000000:ℚ) true)

private theorem packedTree112OK : packedTree112.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree113 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree111 packedTree112

private theorem packedTree113OK : packedTree113.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree111OK,packedTree112OK⟩

private def packedTree114 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree110 packedTree113

private theorem packedTree114OK : packedTree114.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree110OK,packedTree113OK⟩

private def packedTree115 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2566271075663558817130604182919281549126218216516864858105652406662671584681687811958415087906280521877687008962376626469286889726163793710738263121271452188210657410457008065133423000365654580278317541902926166985656412632525170414771139697262721 (-143904828732347615997122883/38523312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2372369565792952810753014551685801374964609385746801700670953210623589319451330306852260634938091086709929880737362215486431686325275343507199895988850790356633090859029400920368351404233343859704728969569180178219038425497059751026804491042910337 (-114350745760922122730811189/30818650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2025083745969742574283983675217912466371909214520595331784780556005910571359072583292329853278963253813053497343285759511038948929362429176803421109160442289692658670200829668778736458864907241746928409759098448359373703995889354604848256194072705 (-282647069948043298580888877/77046625000000000000000000:ℚ) true))

private theorem packedTree115OK : packedTree115.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree116 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1913815578911669283994642760223918007772806514667501406514043532360823306862890934166981348560812988625210764553407402125440856674865156259339435058997312335020678326881459775533789827327647718156792173591987704291402818961530011801599704058609941 (-580287733668913260302527431/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1635418735292011986907531216486726921616374565129408646321847869724540348918659771505635636978991343739514701263109819121580268593482631029468140219571995852189987217512279718032236515088216790458291482237932177986380741898124998777862761678123286 (-46520725614057071493192087/12327460000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1438852546200597623595423192624487998261931488285504122654166839186074340841812197624092160630538602829603387656373119997742157705432573857709620262276269289272183479903724833980754817361769050375959244396167733633843169178640369404046921440940161 (-57166912043080354720073031/15409325000000000000000000:ℚ) true))

private theorem packedTree116OK : packedTree116.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree117 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree115 packedTree116

private theorem packedTree117OK : packedTree117.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree115OK,packedTree116OK⟩

private def packedTree118 : ClippedChartTree 988 29 4 :=
  .split 1 true packedTree114 packedTree117

private theorem packedTree118OK : packedTree118.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree114OK,packedTree117OK⟩

private def packedTree119 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2258394210922061195378854592386127391575244597763016272245332873467785577642062878239362636029483545094829700917125914861117075507997683733398187184509452811758204195820410102195967450716266744348079942756106494561769753779540162925502097969664129 (-18093213948616975178659467/4815414062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2116402516191209003635665899336271720754256952292259596934937088509851681997176680274159427621230016219478016012569173375740846775910749685659541840553238175927596838654285665406321509893086094282285725434022571579668028869839103316019922645606529 (-286859108932866391041064683/77046625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1885232093167874101669263096007382305178117086072855987824827124689495436320436726372951557148651775362665986090764259875600299925337445349092086530537010409670352234357188938506348373587429632640761368100270681935497467111333600530057569365868673 (-566045815959096510118406889/154093250000000000000000000:ℚ) true))

private theorem packedTree119OK : packedTree119.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree120 : ClippedChartTree 988 29 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1306059169004452138647370806524397648379642518017548288500788331883875155428892611445320167578438463881896346118956239713013744439273741166901824129654053048484952657108665895843417624476651512896330121476843824243498088267052810338666992041664789 (-116283464267937995847660021/30818650000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1972536927076197634882638334410028506776449242576835073844301296831614647425890232685122979590118435307699119398745679203854713166337347993650452290576432765975857985375991451898973399617540193836631743409027539948823179778919697887952297446048021 (-5798911212124118591316609/1540932500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1633767229607962184948575031123902435448069332232375137961147483210210416322265280998781528884212772698780988552987944677829802612170194331058556862044202351431015484860695735490708684795696151519958944465830748780819517429525249549341339740336405 (-577059797006801254829757471/154093250000000000000000000:ℚ) true)))

private theorem packedTree120OK : packedTree120.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree121 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1379662405365119862242833935482732896384188146597886723629625723652250244202196280743900059466302863351937611732971058179988984274101226445701282270245949134511851833570896081597859067700889904913633227344001228774567141405763987500854284996456577 (-3741253398327040331186877/994150000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 769770511741910596134671097128019303796356351262010715066461069190457022957355278041253185576889422313350664159680041499429890525837112729555436447818384505914980971742071013017495411122342130129334769871658913724495497840288080874417872741781782 (-370404171716250474522483/99415000000000000000000:ℚ) true))

private theorem packedTree121OK : packedTree121.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree122 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree120 packedTree121

private theorem packedTree122OK : packedTree122.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree120OK,packedTree121OK⟩

private def packedTree123 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 1457486130204760926028224470012573961664044990119135513152540342709592532702302744427458541347045203382900216146838491334041463394490493900687797114492722416018745873254478895645690471808845383410533632023080909785413073827245972694713359505645697 (-142920859350995356643935383/38523312500000000000000000:ℚ) true)

private theorem packedTree123OK : packedTree123.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree124 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree122 packedTree123

private theorem packedTree124OK : packedTree124.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree122OK,packedTree123OK⟩

private def packedTree125 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree119 packedTree124

private theorem packedTree125OK : packedTree125.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree119OK,packedTree124OK⟩

private def packedTree126 : ClippedChartTree 988 29 4 :=
  .split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2702198940581785102417355258126333126636724501270258953441834586066581319901238636585907679060339122684237488862049185504251143436659484512269685879051830857919136559297074682233729646543878050238152840643621579547071043560336567307843838684672129 (-229999017055730056811884101/61637300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1632869834681180990945316750330877853112157844877286850632005773823476490509065993811792644362468497911884703673505621135421958085443259997078596898985485606346210967056843427234036052138923068292281826388674524893951637926658563519229850444136723 (-577875417766400491280652999/154093250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1863505410015590546016084260554719031204299459981920742421750906366316076302622405699715927659156516444792808187931808086255426598517740014572021606168397131757601672890056137775337368947760752826338383543207504302573871701781810165877729689268353 (-1158727929142521885477/308186500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2046805402064270346215033898645858364004701134265626084328132640326835143318991291772952915310430273821383115564449438825885434574523215093087889670538537389437897972609776457782852702138526565518276661897089818907032925238046300531189048960213121 (-573863726575319733763701699/154093250000000000000000000:ℚ) true))

private theorem packedTree126OK : packedTree126.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree127 : ClippedChartTree 988 29 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1846483401749673863108186761240739632374660761429919944123429680559057332562791651391216351082189515068012995853944497953150299195581302385692996222556964183204659305241451713739369839473825998077151677106364078386873048740402121315749707575283989 (-46457650765202368553402601/12327460000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1373169973296661903697513907239368572294600607373357083878196399228652979549247286265947722145773256618208630927607332497012066236116206594208646832997316692730719660817387109213427648544577694375848859909591834554782040072029144112804143326630166 (-1160113768656910352825313177/308186500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1306392830195409821564575770673197043313763551359426133329910453631033920433264119402445854525893089836689309647496779459170958488607320858529434571825150703955086462829190644860879296282638191612741780812266171673002699760593746257980587671834901 (-578945666770536322503531309/154093250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 732457032289593155962025053179842513659251393944986197511191906635156371551831272286204829747226231765476316829959258696818436578809344078391267082798659560482894686524849870448484889249551989407367098621775241884125890965429189351879157616259350 (-287496789001758055184161647/77046625000000000000000000:ℚ) true)))

private theorem packedTree127OK : packedTree127.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree128 : ClippedChartTree 988 29 4 :=
  .leaf (decodeClippedLeaf 16 348905392687969922519735268901430322656687248648725880025726723602319531602897387788439152348288019886072182459556430652426504224162450984360100710113269683063541247533841101660168047219737462909712901925674529061206682251817506758074402199511309 (-1159312003752500783013303153/308186500000000000000000000:ℚ) true)

private theorem packedTree128OK : packedTree128.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree129 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree127 packedTree128

private theorem packedTree129OK : packedTree129.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree127OK,packedTree128OK⟩

private def packedTree130 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree126 packedTree129

private theorem packedTree130OK : packedTree130.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree126OK,packedTree129OK⟩

private def packedTree131 : ClippedChartTree 988 29 4 :=
  .split 1 true packedTree125 packedTree130

private theorem packedTree131OK : packedTree131.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree125OK,packedTree130OK⟩

private def packedTree132 : ClippedChartTree 988 29 4 :=
  .split 1 false packedTree118 packedTree131

private theorem packedTree132OK : packedTree132.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree118OK,packedTree131OK⟩

private def packedTree133 : ClippedChartTree 988 29 4 :=
  .split 2 true packedTree109 packedTree132

private theorem packedTree133OK : packedTree133.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree109OK,packedTree132OK⟩

private def packedTree134 : ClippedChartTree 988 29 4 :=
  .split 0 true packedTree80 packedTree133

private theorem packedTree134OK : packedTree134.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree133OK⟩

private def packedTree135 : ClippedChartTree 988 29 4 :=
  .split 2 false packedTree49 packedTree134

private theorem packedTree135OK : packedTree135.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree134OK⟩

private def packedTree136 : ClippedChartTree 988 29 4 :=
  .split 0 false packedTree30 packedTree135

private theorem packedTree136OK : packedTree136.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree135OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree136 from rfl]
  exact packedTree136OK

private theorem numeric310Signed330TailsG0S2Grouped4Support16 (p : ℝ) (hL : (19883/6400 : ℝ)≤p) (hU : p≤(49807/16000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(19883/6400 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (19883/6400:ℚ) (49807/16000:ℚ) (49807/33807:ℚ) supportGrid310SharedP49807D16000N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP49807D16000N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S2Grouped4Support16 (p K : ℝ) (hL : (19883/6400 : ℝ)≤p) (hU : p≤(49807/16000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((740528808237/308186500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((69649666837/61637300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12499609424201/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2499609424201/10000000000000:ℚ):ℚ):ℝ)=(12499609424201/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7121102428713/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2499609424201/10000000000000:ℚ):ℚ):ℝ)+(((69703817329/400000000000:ℚ):ℚ):ℝ)=(7121102428713/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (19883/6400 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12499609424201/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(19883/6400:ℚ)) ⟨12499609424201, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7121102428713/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(19883/6400:ℚ)) ⟨7121102428713, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S2Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 0 (by decide +kernel) (small 0)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 1 (by decide +kernel) (small 1)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 2 (by decide +kernel) (small 2)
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

theorem solution :
  (∀ (p K : ℝ) (hL : (19883/6400 : ℝ)≤p) (hU : p≤(49807/16000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((69649666837/61637300000:ℚ):ℝ) ((740528808237/308186500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S2Grouped4Support16

#print axioms solution
