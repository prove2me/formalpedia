-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T23:03:00.998725+00:00
-- url     : https://prove2.me/submissions/ddedf4c6-fe87-4100-9a70-b1a8c8b92b57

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

private def gridExponents310SharedP25401D8000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114246994619, 10114246994622), (10228901884192, 10228901884195), (10343962970547, 10343962970550),
  (10459428575513, 10459428575516), (10575297040539, 10575297040542), (10691566726312, 10691566726315), (10808236012397, 10808236012400),
  (10925303296879, 10925303296882), (11042766996016, 11042766996019), (11160625543901, 11160625543904), (11278877392137, 11278877392140),
  (11397521009511, 11397521009514), (11516554881685, 11516554881688), (11635977510893, 11635977510896), (11755787415637, 11755787415640),
  (11875983130408, 11875983130411), (11996563205394, 11996563205397), (12117526206209, 12117526206212), (12238870713625, 12238870713628),
  (12360595323307, 12360595323310), (12482698645558, 12482698645561), (12605179305071, 12605179305074), (12728035940681, 12728035940684),
  (12851267205131, 12851267205134), (12974871764835, 12974871764838), (13098848299653, 13098848299656), (13223195502671, 13223195502674),
  (13347912079979, 13347912079982), (13472996750463, 13472996750466), (13598448245594, 13598448245597), (13724265309231, 13724265309234),
  (13850446697415, 13850446697418), (13976991178184, 13976991178187), (14103897531376, 14103897531379), (14231164548447, 14231164548450),
  (14358791032291, 14358791032294), (14486775797059, 14486775797062), (14615117667989, 14615117667992), (14743815481234, 14743815481237),
  (14872868083697, 14872868083700), (15002274332864, 15002274332867), (15132033096654, 15132033096657), (15262143253252, 15262143253255),
  (15392603690964, 15392603690967), (15523413308065, 15523413308068), (15654571012649, 15654571012652), (15786075722492, 15786075722495),
  (15917926364907, 15917926364910), (16050121876606, 16050121876609), (16182661203566, 16182661203569), (16315543300898, 16315543300901),
  (16448767132714, 16448767132717), (16582331672003, 16582331672006), (16716235900504, 16716235900507), (16850478808585, 16850478808588),
  (16985059395121, 16985059395124), (17119976667380, 17119976667383), (17255229640906, 17255229640909), (17390817339402, 17390817339405),
  (17526738794627, 17526738794630), (17662993046279, 17662993046282), (17799579141893, 17799579141896), (17936496136735, 17936496136738),
  (18073743093698, 18073743093701), (18211319083203, 18211319083206), (18349223183096, 18349223183099), (18487454478556, 18487454478559),
  (18626012061996, 18626012061999), (18764895032968, 18764895032971), (18904102498074, 18904102498077), (19043633570874, 19043633570877),
  (19183487371797, 19183487371800), (19323663028052, 19323663028055), (19464159673547, 19464159673550), (19604976448799, 19604976448802),
  (19746112500855, 19746112500858), (19887566983209, 19887566983212), (20029339055723, 20029339055726), (20171427884546, 20171427884549),
  (20313832642041, 20313832642044), (20456552506705, 20456552506708), (20599586663096, 20599586663099), (20742934301759, 20742934301762),
  (20886594619157, 20886594619160), (21030566817595, 21030566817598), (21174850105153, 21174850105156), (21319443695617, 21319443695620),
  (21464346808412, 21464346808415), (21609558668534, 21609558668537), (21755078506488, 21755078506491), (21900905558220, 21900905558223),
  (22047039065056, 22047039065059), (22193478273637, 22193478273640), (22340222435864, 22340222435867), (22487270808831, 22487270808834),
  (22634622654769, 22634622654772), (22782277240989, 22782277240992), (22930233839819, 22930233839822), (23078491728556, 23078491728559),
  (23227050189403, 23227050189406), (23375908509418, 23375908509421), (23525065980458, 23525065980461), (23674521899129, 23674521899132),
  (23824275566729, 23824275566732), (23974326289203, 23974326289206), (24124673377084, 24124673377087), (24275316145453, 24275316145456),
  (24426253913881, 24426253913884), (24577486006385, 24577486006388), (24729011751380, 24729011751383), (24880830481631, 24880830481634),
  (25032941534208, 25032941534211), (25185344250438, 25185344250441), (25338037975864, 25338037975867), (25491022060196, 25491022060199),
  (25644295857272, 25644295857275), (25797858725012, 25797858725015), (25951710025375, 25951710025378), (26105849124321, 26105849124324),
  (26260275391766, 26260275391769), (26414988201544, 26414988201547), (26569986931364, 26569986931367), (26725270962775, 26725270962778),
  (26880839681123, 26880839681126), (27036692475514, 27036692475517), (27192828738778, 27192828738781), (27349247867430, 27349247867433),
  (27505949261632, 27505949261635)
]

private def supportGrid310SharedP25401D8000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25401D8000N128[i.val]!⟩

private theorem supportGridValid310SharedP25401D8000N128 : supportGrid310SharedP25401D8000N128.Valid (25401/17401:ℚ) (25401/17401:ℚ) := by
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

private def supportWords : Array ℕ := #[1015133006657375135382198591946754421078274126353859340938161464320421907751057288613656334027394542328186528555105451111265529424033923939362913520889949471376887728959315351544399344836042490201791769029156445839278846475170211252986138459343447392802460217464384883838706337101298946048436380341157793920717258661290023125075725551940586509508611239878890909729401279742109406264801798210617747683621213051724140,
  351073640319871527580995468153451928889488666101674534069384992469210272557473752914919509914087936289837641798157436978414489305989203424915493934261623041991525907948126700967406367345534586166025698808746110351505895570928598555199932521646407966866487194804971858396682786291458019793131175734010148624998920319684501730899864455299432766949447409375584142810203531923514741083822974381299842261758069341173994,
  907240345671092377253663977013470690407589676535582624059992146325668367071385416480185539234725184928997820920738127523223285447798668588173775539527219613858759038569078078039910138524322758052234066790086886036216834610765447519830665784555324425138200882864348097438861487552699218277980236049691910031048837910344135433001885570249128295336444020164141939373365954601260196707391649270606561816734255306405858,
  457619583733293841167740339099007517411407600502241698246653842683785489959675708531190531366115726453807598526529430588891727519925030903843442275709092887601991934393219737861642038711661736463731589041273572869656926370231745424831866420907706427374068267210036233050548086680845124744626904540397225299354165517435603715616532076612092389470982132682622548030781867303913926299559028097836223571247145974154073,
  840156367378822713948059743619549591509784486089594847552520598874203330734003291910159539268643112381494209342761903148549756340635025616901674938263318084137418939528721378558534186403262355048031482411071609170741965521198916868111100978616562595840205316615557747400924671115578506618762765214848402390031862317762800181605509745405020334340581553729727581930496505296950969100393367567408148021150627141510035,
  1021144146462280048708569548769653409372017574833745051844579523349459240055672214256631954532297870169312106232836821819932046577642429920340732576219828462688116120172762499781125932988199704387320380862404081061371965909794551419403461982318358263797887247022531908516843438171893520322087939667980831908822803932114033639688757864497409441122429085750461089601298527024266826034178224506930500940653228796410854,
  505505599778402648339973846934569410099387281418222348171222271833877586197033442907512594750670541306758778123436141940583780018079106291336549088456129532583045901163859371624890433898312221565173847386480041714320613747538720388329856009353078788448483511059063774249155318635525747689052202294058399142981824030539699257390600463795517435684182655539974918043753096602437296866033866909280800230320179969029600,
  554685903985173453863565235900999575118533346152924208277854972926813039067679507696245576276949731166300051589885482908774217223014453797706215288642552319476058671921473716022163155703306131968954796051198006786882179481557717514203217304325637029771242653547982468675832136905838058706995037640833993021768676493197964322745175311103163163643322997468560058892419484244105520067850626866227836640455317950293934,
  1165639901938995926478929063131820606028279061956451040520667954209672556010384425831570400379626581253535912021813479302329698627093607735828349674425321852721906590918294986054533769390327186150129111859237742214262195818351024883827079147974650080645080278004333730406992192955359790989273050761363138445115778558408881650219020548159444652194847067918773242206708094319889290818310862693225739984890129295609990,
  1043621535197091636911803526899179597342904291506669249281856158304188714802152814071235813379276737196975890261955449215485829845010333002927182464088034047206418026734879587781287634524684108978745109953245042504191921478588635721105572363927635925231491531136266835828133231076162948989906292976769813524634484035093217249271662442891025195294951810045636024617997167140668758507956763252803950972831595160992943,
  861045479256534079608402806397430560396245961814902704573374441490440766138342990042322020737426679385411034948579126297977730115430654163348326395208200412795471475391974853577885609843898757772236838990318828012353782006190375481386129522692032111701885186213863835619658463882699474004689105378727753619337870173020606593485119173861445471496557161371256119201581697398403192423735284180097990229574597811303402,
  872152639559954282720886805172659085048700743026314267274777076621485506773440641553377337173814109894754227864909543255428930780764269000301652669307394358829000052948182095487980841348381893525934096856672451875744898642082256988708467388854701153516632750647655034014533110554752444019174964181386179483441900298542172238538647746751195670644294555016115653826538223166766345952812538606995774552107439766399022,
  1054584562850133873594027008376673568676666829831181230360077105479554441701965305786719688398446166006742348363997605923505598205817434463523474129094714491034138377065694855660869884863661602735971244398997719543851701954815367250567266257870584076554392302900546349530309903982010564115392476829435460052318728229465828406182970994575813505398605277649742515129020105422178183040064103046516687431630400505900519,
  692722948363940407798911001303936598130670156535450047265430431521611260300862346225324355462593493405583019714196569173515381364319919892857001214563119591061891481020530173408309296699359592120543108470245963102913773554124040922018630988886142382060120751010592849709283420369846549465526901199148326709601943163413841161655533430809203080027495663948788246818557560573675800767641888589336516890796576924071402,
  966509578627551766609954485506969533171235954926219028337303549156434935773353176298397299505160912091494092388054595335311720465276596389735882743066944247934076938689622401833829649019972032353623438717118101675143589681997677815643609736204684987400231302735249582631011211559342115393252931127507317846157865448564335215804704417271064030215495767993277831212219162801982769060321610578132458176953638556339626,
  521672244071780503999522199734968640369348111306553125472433362081170509432118994053838420331871203238713224464857308654461782062447908549187936357333434177514836100069964385720068907056086143248143773166400372640211903022625563664420379253289211010111191432953582808745413257548113175811820925252324845741488109670715975358066008065531858909596532427285708671220940212898454889254140860892755568734901835149839185,
  662528658956523884454571887959714468784009812869396989243270278157418423539153259764138625284769253640127091768263848786951672247059178456901356316551548898526238092134671368150394602391511392849570414016579567357303503802857599654386857538069069321450153692607908970352860807523194662063555576273817967284833180146881685704207689719399429240282190245709241370694976799816585505801464459457780291426651444169759568,
  559323022210604780834575566041422657694143042837286758708357538701400877822715108308027361670288703954485474155974300076677129048329498538623179605609453030614067417580863708290203225898078623901942376633613536226282160939954426246543192293223258099676552061948139313589262154313272502422868251396213607313097579999961911746812861993628884530152974919828365252865381487002664110325673342095574029481139635491726580,
  980027237714388299218286362278820229743120377865878670363648369457079675569337896727510339379016875883380064226569800105698698553532448248122258442605011826392021257340060691801062869455120559539116840980543006914088183597725540334004937150333070163406476897778942155393257927557462241027979294996762975324766306552511691383023330896581068065352134121481574452745049636191910661741233319173946595244306091230720948,
  564840455898538983524675428255185770260208491427556417664164389417537908651799653598113913756906958570659659871686333247724108627965206822489032206487779315992664822684473656616465310646790072316042171026037885717553690147019054631115495717849217780693052224066856058242038494108645218226338685859339599253367285383456122805758195596496784460674647946092733713977786400880681660931331219650692933412058490394356302,
  917152231879859474367643262990835620552544966363760610145443202129879070912150286435098269585314878931666937749057982031851352222103974823347779222681228091784178179079743554697938038154982000230025805438398413357856081261363202377665013216224965542486059641767619806728344205975635716545209549447653681785049869094949048640734743521151775630490310083343455347472232614610013047529139071461326952164656632060687246,
  419928231538164855596851054431462095266685554997649305094026910740535324121680131357796387434752001907843037244591098306606581707017000355053245577289724819156427954152193047376968352017588544419749362034752755604573778990932099997367843103491429557067596445218749124691976645619013745810408604112793197028809320650659514854328220500281439807429310230174943249282121764393808312478519956413040769959933833693918360,
  410429206517516460735733501906328138903831595126350972422452842239416889136705667159935203851520639530772171682387769020308111128424098006494734266866484041921740518119079396509038246561074886133606391937255654868647840088372944442481815753928731328625106273839030744059502765742029768446230969974070801433628462692103250798502193089099293514282206543670598114887700852506829730735230680002719143344286094802169540,
  782212895053017191578512263945770101761258900589253170223161365770151861696502092583827655768088694517817117237691148431518574076433208100741181187194912951497515013791231702666536325908390662545430392328401812494626379034823405884464396152002914225529589691674618476497785071343578598483439920394883900905880506657005420187883407900743735696594514574772927126042419138868878963731995314776974736169743704733678666,
  1057989679755846953889404412660674514223553182557170131886960170709214580769085860546143385656545041147214864197932995756505500168686327660377410621206137112072885132061189273231533573702778775802738311295388816372541673562122055020337354232413751646080512652233538191634020271722195828222472481121431545298931831719098176286007122505796797222230679669197319731892765240887323502683191740570180018032422615725861283,
  654788437941580286294942571486688361857231656004303269752020247418134775659963644362554260633561184979587228107674426594043253964158599804844312909471266537208626099962073977398274721070168619322715434012566667672684134263967248368073665561841745935296487829816307208249534003699143035729597939571633627734002756279830140947957803653287918841956831272084741419695807280802980022689335125966677313177331748674135085,
  641785123334948169999658972881005422440655631309269646885802884429979346920586313361529280169482103904501017790014016574235531351783168257451975523798068656543285139040117913224269026959466270612951233527449885075836405628478001393020611390712446071387049712119519332239828610884921895895492175488298188816988958847095901138402727990448946095287153335125426503875833802254280679933342897908179044011018828929538459,
  1033853610028303502450490290791448961046673166898576354794672900624046588179236852644769547643911770342201069653582200999285891143803971210156205371797509099582127128612475433069145918434155330554564671436482996805695553699430917102399458161463368909517693684029995536600577802981748155300161921910570181312173865581845375409972665201624190451414163409061172741909572352036265674165594269374287257841392102541930567,
  909207258144775962073593643256666534939062332666167518245972419454158100673009289314638901456683274961916966958896737463170841579245893451098065571196012319639875598113846250366159643806890297395987293199700791664704530625324102031255892640303562099348776580932874632312239614659077946400357164788249926899075509720681465547584012162126153006227397477494736544610915054029928270624371996986885423818738292825100370,
  754170801470105853749255720068724577923109876140857308324019292550676750728184767700063952107991492143067454355666372779842249265347976184356131178803932781778664081502945590301272023477973921405042364901263044057662509579689996949842672244377515690235279927968797866364294364338137303771572410761227440190372503856610243410196325133289299486628157291733036314060596247574029999536324657173852754993716862727227859,
  461924048882206286745390962040387674816437621748190647269127366448837226835766701879709572099511265557469235553473286652342818625157724749954179092236584838352543737809659447875428430886115051491253808538795290054106006220854044589444994587484130300417920610490664083610507056979456728251796899526899015963863336663629452522605561010673158315181248369245613648122218375587742715393184576290268133971211547382539690,
  1092399256840230613747310819900041005295319270132426280484182485378416735395534422874324044312683083871999985231585763955755906647516682716606534167309531301454611631032463943640183476524710939988420088713018584849173133099474884182505394906013360319726534608810692744189940547150433184183435356122467361985774624724727431642543959351611456518282230587135493969233523654833499038052847655459605507288764544147264040,
  1110203710092470015906161986434309965735350289041679873838556310027274693489640911945564394677211501057482763482833260607936684741438181150962135548791111173212122018571663159848336274824789397725809033549886979782175796986193322603955700584883917088594201248834627362646448347575443334982574642204174089858580438706478167802846356323156782332064402402753960470674237501004151067960325958989103279043492638237282585,
  865938098498044960962039329088001185101917653651248122505368152673140882616441006978474722257033670127812490042246079453592130313037223070412967106351529802388073543725593001477444987460479636628623939460780364321945343471673066159481399885417270397312250703582040046687948462265983626233298161538808649005601356630739841206828119101724097702587148622830218045267515702831987061079605773826434017720967660026912685,
  1083840503525996752497484234944492806609990650461782507941119208138050394702888758957498089034699885598829093334264133538315463782625751750501205667433030049147497518588649776351909956793406619149502771256325257054207496282040330642486962047291077850006181701551556648577824423283110486110247609223087053685309894109877742873533974857214004123159519907057922429107204353980713264028260454654007804603038342125579437,
  586130749102562506356467820369645341931362936467478514102398873006744488632888561324400621605808236401734408248443171195133500193479180726845151619362104785306709373739861685656464039555695504113890614343809603119967980840083710285421244612270222409021028956760045945107768913296975574153845224816308164600598025021699149986130575848631497528243269202887593580385890892181165488090347959089361398037814831835828749,
  873544335247089570520890357413197168112911725499714570249130429190170442932883601268830169772121136266619668935359982742673728510456469354406620628739413276802837948605229258453390054498501725142960635094504757095198004281217107855142710404685536741824969483234938307578018771499683935438319373580152855437821414549018355680120350054992425458087320133568077035641004494476674561201185297374050904106868087781796922,
  803434819569976121415003382869503764029578595101849236381821803709441723721750616625684296644689257907103958614591929743807642280606601705053652626648161631760200162053528862200546880534481641582221909484861161504226110804905495012683509082638690226866986930931120470027475014777678030765553426424110324913867967178293005095076661079041312372642636351376694664184794675499115160934302880100043149952237037683619666,
  613866366838521152376457296319181995939171539123436436796668665891400666888534164465783073935179361373756200330168994699235497763416123226500505695389308643971070528790873331418211054179757158215695059289178360247951786293655986873353513624321614854541468701161801746957932929233398150442300440789188006403664173998020386598718295107458852989345076623824491824384630245936994608427492865704078726431607444949273079,
  870764671401354195192341671736008829103045677719586215981997195879793462618608666132550020501526950649607134466327352477705875087992728616557776664927320467940427844563200098425050794811108974895490733035819468742061052072763512500329439709086652937109258072538200938836952368841086366149942829488763063973714403961006315739838348194381853056490837234460595886746101846174575729706996833271776382586893859045614775,
  818934030054975997686047500952770763840405112844465624489203326782954301256555885134947620666925142074965306569271780924978370778166835194256983290413161296633724813397209490066714007777284215454599380805438225973429533939915858037619056739605049046600735100776646808139134680972858568062991571543840125544798791987254020163115368161578776007263892936221191801564019158869422603457473618301745594095094488618421542,
  1091990709373760824984261279391912513402004685573858214505204045890149417317875398229084881811909541049727226263608384420267230353406530504479906928557616738419294816781053006184685014513261746373991522296906288383980106910831813430281130337773101745615919534660914708561490409884232330402316949555580463392338763030007990668252287669834104277196798079239705211292694167217903811776298678937120587474896607270515033,
  833475010797015585211258109349060782542527696664027438356377507035497294211846014503231029647455736392741003387421379484766980127603197324785009154856855093020017955078216688825065229687186051962273469847108288894809601180348635861003156167761030880613889529786828734717479586522946751901370803575833622549200439662651046047965994849354754521891212892714885120935577976235467659037064630617059087681202333298191522,
  853193275636510343410970214819773494467010193898759797155047353917612112781487457591291326591555563910324242005806964928272120278934560153511341058508240613266441638538822989410905881407128485913711767981144794960726111434314745275774896377573374111176395494998055946544313875636947791548108314608496407248977163742353323717653084822061310758991510499668901873865474343325556949953200285326545764369909173985367137,
  717417485832106539660760512827334403048702900423097313116958285232233137969057080002072561188888529204995662553602698911987092111303186217061785339116099766541440564582525616301127540154367637160325599252828696412790941947833689824216186514292505051497889447580296371880996665374145306407075368244141501353658336474697431190468967545563232147299238300690415437794766360042421497148803180144646118644887684953216883,
  660309355948804514375561122320957506215262520132141179038426582616109201068158118743628455552575771102624646153907711447834377159965952163991691981749704521076734351022392950873120114520081625529846501477124971046767158146357057166115136899260975406524348617970596278009669086860974435318763551018019630473000284095828052010328312753783984883611623730545736493963800070837608218827644947886614825046108167486201331,
  353655689911993370506214085547042757491580592633194453803527474822817283275599109132786107650284453694120784695931765596443854683170387806986475600741508912912842071399114350503016072054430569964035026619816239023523337197072957712901869328867573636177174158832694724213796236139219404076209561114049379905671279782623191941549230134143279753729196930594732954286188397505258220267042553576228676002898037476998682,
  2353907692904320455079818658957893165532988511915857581661583313624732748235961927608353854434395181929624790733342750816317489244318111841693419942695425031136367302077785961870760153395476896217983166659460445208548675752257866821446947133323670257157993590852620152929154488571864226907355752546029359676434108599621895780531150467808]

private def model : ClippedChartReplay 128 765 29 4 where
  core := ⟨⟨(72354410759/62871100000:ℚ),(737480780559/314355500000:ℚ),(877/1250:ℚ),(19101566763/78125000000:ℚ),(1698710850517/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25401D8000N128 (by decide) (25401/17401:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010439/10000000000000:ℚ),(1553997/100000000:ℚ),(1553997/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2434849541239/2500000000000:ℚ),(11978071/100000000:ℚ),(770531/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000453/400000000000:ℚ),(3383017/50000000:ℚ),(1553997/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9739398161489/10000000000000:ℚ),(1678061/25000000:ℚ),(11978071/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000453/400000000000:ℚ),(3383017/50000000:ℚ),(3383017/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1646320576533/2000000000000:ℚ),(42133977/100000000:ℚ),(6317187/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000453/400000000000:ℚ),(1553997/100000000:ℚ),(3383017/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9739398161489/10000000000000:ℚ),(11978071/100000000:ℚ),(1678061/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1646320576533/2000000000000:ℚ),(6317187/100000000:ℚ),(42133977/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4115801439531/5000000000000:ℚ),(23210031/100000000:ℚ),(42133977/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1433029426533/2000000000000:ℚ),(7419351/25000000:ℚ),(320823/800000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1454329282729/2500000000000:ℚ),(25264173/50000000:ℚ),(17891531/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1328774716533/2000000000000:ℚ),(320823/800000:ℚ),(320823/800000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(312500001427/312500000000:ℚ),(3383017/50000000:ℚ),(4890001/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(312500001427/312500000000:ℚ),(4890001/20000000:ℚ),(4890001/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1753026416533/2000000000000:ℚ),(31463393/100000000:ℚ),(6317187/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(55973004263/78125000000:ℚ),(660057/1250000:ℚ),(5424193/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3153432943651/5000000000000:ℚ),(25264173/50000000:ℚ),(25992087/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(651224121761/1250000000000:ℚ),(11393509/25000000:ℚ),(11393509/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8231602861489/10000000000000:ℚ),(42133977/100000000:ℚ),(1446417/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3999999797273/5000000000000:ℚ),(5236909/12500000:ℚ),(5593979/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8765132066283/10000000000000:ℚ),(31463393/100000000:ℚ),(1446417/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(55973004291/78125000000:ℚ),(660057/1250000:ℚ),(1234701/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8532179286489/10000000000000:ℚ),(15625839/50000000:ℚ),(5593979/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1743749238979/2500000000000:ℚ),(52538867/100000000:ℚ),(2403421/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1433029426533/2000000000000:ℚ),(320823/800000:ℚ),(7419351/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1537284136533/2000000000000:ℚ),(7419351/25000000:ℚ),(7419351/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1454329282729/2500000000000:ℚ),(17891531/50000000:ℚ),(25264173/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(3153432943651/5000000000000:ℚ),(25992087/100000000:ℚ),(25264173/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(123631270017/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(123631270017/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(123631270017/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(123631270017/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩],![⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(111189599341/1000000000000:ℚ),(111189599341/1000000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(1004664057483/2500000000000:ℚ),(1004664057483/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 765 29 4 :=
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
  (.leaf (decodeClippedLeaf 16 3383022176344861460754180428481765718166862451719824558522203500715777031282904089305526642228405019449310139579001651115278617093202836959335431451742932210240289391847979102827290308056770942249803846396235886420808977858182186817924195302605056 (-24497434097379185430831/6287110000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378196200899064965050947426091974671032324343165445866133117786627268167312110147229222594663901596950108051820823015773770943691889809465245466050090391087671837919775448470165599694699774496142964952520474967936738546940317804196807568648929536 (-76445276415524153007206787/19647218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382826876453386196112176442532678979829625146915734201647338213765221376864928901085362636612120473023415428934635488904499292259995395910306558371725407228017052679533637344044799320658865431573846595314192581263708288585372868795036833968652544 (-153100123422730034388316191/39294437500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3383005115604808578096796171122162667212535326004558104426077465146766498819871965351093417132891539825715139516386570472236253221731668346077769363618164964739529062009089548272369461656433265458149224708838907194508380586108773888109203597041792 (-4784631025727858994292863/1227951171875000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378183594184277806289419344444275166659166609119759938355610339635123183815373081060226889098702134352988548126286664765579242085406676626888021871433433994454862513554828971546946849660628937867043735642498434526939110532541688601788156024025216 (-152889978008524152750897771/39294437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382802913276518034192193692245155113524381852965824235087328958997092901384552704929398620190544237214326033290154669755464798019161106132760189333364612562359842224528565445649806081962344530379454399428154596281231757177725092242010287342964864 (-6123961605608458286552217/1571777500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3365870636689200703290401183439106414066354499951955643093715381137950555226754921567692160640382524517855378136730431162170162547530307008724961163504801258088659043903600520992466038076428724573654078790848793882839725639429642042485061629870338 (-1218661771658764661757/314355500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3387576977188077861563587978501289980292429555781220271261491244835782029998444945453452303589301262126483014925705717967822419263783834946599461609844234343810884071632704182875595355935258629758193997966632593036148960174823093328757536409354498 (-38328776705756136700713849/9823609375000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3382942863438814119695446972201787490719849412397932412110595674730365097870142874739108920657326434789621370713017820162916045002006028454129401363822115681706582163546476269438494623460735107235250210444022440720855499833555214379034584360005762 (-4899372018220878074907/1257422000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3376627550503729845126833414634599589446601931358136227106292953123878714701535166301880053903004427233872472283676201822220809954936977026429561379532595548958682200054710040936153473623568584669936312721526613521722405046092563224342633252069506 (-152819555552272664742481221/39294437500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378179374581394721493241259132119516370825569099351236677477836811979167876780095647827276917601840752235973328918227249551061118913662364507670968904364164427722715895591439182394582040350405101084853949625292919237807308755255666166697163628674 (-24462366326662510338099/6287110000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3373477877420655120642767032383535550196185835087128281395332985311227166234702241811301441908977035237141249018067851480331779077557493545530340432311157355102607272341622298616928635931409058616861966394864527552602041033494812090183700521951362 (-152677006428185126284762989/39294437500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3354131414951595395337210398504090867386272020554630344798948477273007159031756091128360539934382539494139596244831462582722240833887204133952984023304197522006416879993337851971751335130147325984416187814592278877237472972260577821751989649887362 (-18975178023566054413414737/4911804687500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3373611524225557643043855199730860529406941736249123116174701276572437991620465804317867099604764277526078084336660832875052596376696074015264135801424336353162948957058477822889933322261954177269517732521566396193642048738840944270268832129683586 (-76341529648560709425118323/19647218750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3388137741573723983266798095649448016102891694367755752453715211906991766462502877990779684820456144179687980400547112914530898457579833449420587893110079769807900446970551293420226282105043805184377594098646658903224497211818073340535765884305668 (-30668097268628188619311587/7858887500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389037637005917325508036954927065605977429008629828330379502509092526072214149046384814714827938378785533618032433154335875220274046242750741396187282139493524274153298528630739352870830918625979328374642823480315347033279035468206323130106216708 (-30676242838796726405064087/7858887500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3345147307380545036516306335682252437492534378182017314048759787585363836449245516162652612945677572784542901298608191846786016182979981387945335814475304084728133872287102819886635464019451086261759843276808062001455128147633859594767395392143489 (-3784870492838202159667791/982360937500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3111212054685252141874978930624263695320360365722251871381037667051252382082692070068652280563775998971589406187651922275442422372015806542907589044751713968666376434354170628367944075897948415733259978283630368054548059233809606766732326003900679 (-153416342749345501891637529/39294437500000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311723546425627040535703632343353434368068083819319585730646632657247066159763499755975395251631613696716771572279948206020767127137283571755460220207238823032814447380840692176951511985602178051661946404622268611829436859156097112414208886984834 (-29976425695019560537029087/7858887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3298705706873585979654877234692137281092726423645255956781204792218905492461496439980103721336101241767665733923602053075727829324508216344128397299425482024765021762388086555444046556363175000443607078045693494890359708575950785216985363083337857 (-3732324226284020185149303/982360937500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324119385256350862945753311268387859516685596005833291541411177546988361156932456596053685617758335655291861099337966716774898613305483783153298659231926199338954549056808946566124897383332537629719124172331501757458537306457213286021547792281729 (-15044314271091122173394289/3929443750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2540333124646009248342716072036392472074938746972152404802001438496296778636648524333533457863777425578974864283177400155051607642780815067496247192516958768318634250382487593423169577285214825336540498354987361411181213661728846141448548366905473 (-30519572229919329811036587/7858887500000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3364868585192140855904705435030329327197708214381208761463661272236456762961239391908380026563158937450655066446505046183758530480488269208476143189182287192043396847972276808411919987110293891444851715857060212944124023603450454804236918945841412 (-76143686651435109843334641/19647218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3221099656239474872022110420540433695430667435987112938937580817365350775129729490355838090233131194880923225144376315800670953108875487789951886806502813189964563232280950241046139410057232153279202048277406174084263974884048111615123948864364673 (-6007523767127599361884467/1571777500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313458193914636445293696721031318103269372458257376852978699172147858877705293537017485296589649943551122153395416933739099447373520066873119075720883376845132447907815694816023851233735977036979315870406873247468243673915238831623393703817478404 (-29992127076657827295848241/7858887500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3369553750926905687809052700327293864489612471870243491684132086381062905732508339570166878585760146398598432021342429541206117372810688427690631551011780326808578245685520508471432891564226034457012275973554450993216006569572272896778473671450884 (-4879981116330372618081/1257422000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3303666032391433295598691523160377207444398515402402233207114545686925305412619643671112053106587227976266546648741661915850847473510824519120517056064091218471130642427603508084398990163946657980219275496489678419317872859950100548482058163122305 (-149517460382499430627191369/39294437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2637438845799548069551224782742829520231111286244234365463007800835459201694844808474741878248179251537165480112116797945737636674593217915575271039582054121794794829464900988180373430281923612832744250801368892806602192442007993889530311061651719 (-306318314202127694348491923/78588875000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3297921069112742337806253711714788605288314363908752876284590462017743168472299180917843830855701807962596123863859397315026660729528645850380782617147155828316327297105091709914311355976220042284297009759256184576522527805984812457048778394869889 (-23881193302588193682951/6287110000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2464758734659415592991830507974476427279740221453336293678593833988595190989139637032398503364454114957373714155660937189303615086004347525564911580970474211967191706849065015999013353371597404675023360695163055019496110620132232213769251758215297 (-30503953556983491240706767/7858887500000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3348076519236433174898605532801279003906324637058223118022508437071102417456013639692699305722896828101516085262799537884781954479690981813165442772687513867625207825041267594837707934098704865227540006484030252731555990821969609800853825251016964 (-151527393344170270172252601/39294437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267911227359732874821818913883521277132073142101981999253920061937514609643460442296471408387356190648698614320623114962973372341473076961213404346397360197035174615975830632286735155389208231628757838518484344854654889981895164769254380020502657 (-36974816915415243399353643/9823609375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3294064404171262566005664737707787237505045531420412959388245953642333265355003473582101817131847669052031016809115939965949296273765110553522138822028948887246709397594605584462778732169608279729558584928024563979140876412376752583716738352095361 (-74541455465424463280600559/19647218750000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3332462634127766156350505428267789263931613812537976869389066128757166601821895071024236001046458072863190157704177429238407764942437623265210610765867785125020566622785740896955343157022360916294028011233803551914860872272817979662542584211411073 (-76652356941434540243643387/19647218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171857515717637700118749195682723514138613086609589691005315487171720489722499722914071955422580808020885508300384179848055776299108630051103217738335504451461133898680505435081298183662753828750833089157528124362461419231753521692754596987838593 (-1021621887364946687361651/263500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3383459530369637170366794270551936388045023633100259532661093779726567393572359567309295726324914299305915569419197307138772630884744799115968783751219199781596199013548966957203544819983756779270052603444853510854948506975879525558601369132040453 (-30625751601338945792169663/7858887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3299408895880009662558233131039231196107519813204047851081325994179346725832660633001120092446541570056014364790336399889478958573250950605666784081396802791634611302519695398421980073873390992165078593003073580441673850248969339854943222958489861 (-14932478938046396764551789/3929443750000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3380299594795599515813800041334854779468210635869241196315581232792168020893287189709309490423619784326233700563886118216993325995895774071643853124403699213732589221233319184862862331773414831364693921256126960689431091825082111140980930524315919 (-30597149474282878411220337/7858887500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3352474621740476055554174952675854435158995858223412533227592825129303423884069497460020207728663421150158951063121961694283229428186808085617244828040173986490387830164779668196566254835499009912391569103167184726173597179521058096133331481694337 (-37931610767037128070561639/9823609375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1342161570335397244722827146502983292515283855593208909769853276308269976039941804971141782406418070231879976081115917479378003347990940591673631377738865607634544164781408225956407495231923926692228643313398923299190679340314247103513545740169488 (-1221841034046937300865184453/314355500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2806212281889954042921767586416555353471163113597222068719213923357232475653066254072825722659254494189989108967608679798871429458333072249962098092414356168717594183465095717363029426204091953945427863644723517439768306875722199328716593974575365 (-30500693298097469778440337/7858887500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3383876984538839352193069846934202551996429332818365020267492049191495538241040869566807855276085351925316053695736853247494777733173765338102550886816493002701883071702809860839781119779953017380656780974040058303134930126346595319744698259759372 (-612590613662085505126902993/157177750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3111783237843449958286996749699768973430539961262343105501016804014564807411163528571988038340070543979661864361427958208233581082082455132256260013258067866644764254130121541372262075554196931357324871475903198014177297063768964764612886865752193 (-245414564302250651278369209/62871100000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1881693148695348962089362449343605075016707694081718117095858309092257011249991966991140834654900806255572139062966113605900426495555457215022346628943824755067455821166314602727132867616328777258875742971603188651668786591652317701698975746457873 (-610997629367633397006114351/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1509705330795427613799180068826626135790302313896763844267314521518706366602195552675580171937561775345790050195352122048175747502311557417008566676341312854292551372937603628420925423480807335920020561779735454828641675353105121346675285268758802 (-1220148637889351399590258227/314355500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3343872778934335521280268062783361272988574318133470049410169029983843811652455236544790271613946359306488966465267582090492554336487754545780074690394067772147382037575404032374903186224302553352160809465839249476728671985592262785803546622898444 (-48427883991296231870141937/12574220000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3294157001012313294440012041529583414665096670968951170356345165905555248907789023074822141873043762539796236579960348815307062292740737971414661657405203047199299198358330711395536852906464010344897147160283184363641689246355826837200062613291137 (-1863588765344204682898089/491180468750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2811396506829930281348046615066242124722870079211596065995819711307726154876867663200719876479397142335386114429760567040273957228219312365759761640788821622046960586096945420216088871680240355027677988327990606940899924672724362834249581746524289 (-30603395884872008214361587/7858887500000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2584278647718972024198450120761969649434107963142926395781293723230899349410980139396519229277353644463581114780279016897669410060509348732359167362635127166364965245709279519034165857222060626408120582030014040400514897425533555297680247597400325 (-152250439999605550490090601/39294437500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357769103340977155276840853202157411412531248960451952566870469855654087929575369794029613870465803267083158476955433672904324668065843759647563044261068591783428265321958511287410352185508728745655776365215786849483674017251330287660719392100613 (-243145693119959012593346649/62871100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2604836813435757036254455338652111363734071467218583266212812865924937191488522261390550731111006284690885915171747161755312833157699062905124056420163009251488256748432294421548965932741997021661617610458554336335557302907872276444132547455807749 (-245454567944960003604155433/62871100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3327845398790036004276618077037723975336575417123167163405052291089953714024697331680396890303946975012633388614941146107535079164844776931531292964538881949934708592754561895931295437980022940238892799424643264579178122224080181708886070255702277 (-48817564455359378056700649/12574220000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3355052200022755192319423721530404989950951677497951255556986125551485011978199329137845547448915172533929734588310210593951771179776542074050354390749960393364876920576020375416358507038478692977304614250849344087433182527537346215653107526689036 (-303686195474996929851464763/78588875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3092050785898293366728575586605734894917837566243995077089536316277327905379666424758846253110677637075956633112576008355487639458009084677937959231044716921955470855981731246073516525331629916181146744364240601905695572762251047018893087249850634 (-121830907498144978146582243/31435550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2020466901335983620346168110885213058833713366294567400524662270837999102582740970183668631504713037939527337317744160761425358283691734147295970211533688679532572670225691958879795221154223901570749006391500300248981535599896396297366863476072715 (-244354581180895561475186013/62871100000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3293278985002477612373877576334565019185266163222673290131373133404127913880296737260878054511639290460280055365802624734614629783457537518367072257817378354079638788177810336454721181211456708781457559140492611619017293882414170770106325451428108 (-1192378906965450940628591907/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3382818463294551372605310172639975785079179745680599206724015971871611393674126045450143532187321998978793452215089380782686252580131531622611539384771167721582065843702904258250929768637540518604395593296407732801968245710187116557358724661428492 (-1224797965956440405169798579/314355500000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3356334438360652412649206419194327098129728034762695964874678372127130048540114101809660594716604744652144151183210444796325089338489794788537569880982993539844657239962722001557329051213705459321394203633196064706753087720849468897975267803365507 (-15190113110509775759913039/3929443750000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352606549447908234599776930767340594334496074428249007802584002835635274122883811454268971588926897864119036153761223663123124415822320479176180298470785056957272286225936599859540003502170010879004922602863419876457195465239926628083191899562115 (-4855437216701353759521/1257422000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3385699670655908068102482019353401925670782119702964507242725570360844435504347520506607986247754377350924085050038914516175319791401768532876256278088992418288231085451629406107465786503596430225933367740591692513335485662494365740401502152855828 (-613625377732513584906049881/157177750000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2673334147979103378388539503804575783852018099900227800844133322602206551521537603028977133468016041644037758448743530521862813158039777549439166449665135151485623507479672026329662772512855899224766183596219950809665934498206871431462116107583765 (-76488719500337813046949029/19647218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1988529248050861675261065985811863299428050377219296276062497987883611626157372416985073266598794561835082807979946852267384392760085216437834035133298524113329146025492375636877640820660268983914301775770302123342353958160825092639807689195356438 (-72074505759276550756445637/18491500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2292373631064075159645706374240231261474540259677317352870044092269304689446544765549149283136084786498785347723536874973926317815384857490305431373989983282843000008231590964326778560542538523774586976719858383898070288523761755792079749317386517 (-61283302256149306387288491/15717775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1305103715467628299041604146049122638795170351843105607788301862992108537544569483136125677822909778777273759481326908316592119329703101332503889642143455567363329482353956053782861675873967427973166711127347384155122231333671038043712047293620502 (-306865259355638534799120837/78588875000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2753397622401044914179412368537174405592490306996408064805365792878135620842762851674933585274727759461090599593262394942203789948450122535203242290670856777711254535864369714081116163528763719331753089466026028240415287383159399411258979240378647 (-1223496451441623863088365523/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1929499478171880809176770729958906212660174886540442470328209475752192193584488763952222606333223860587198391265741491179130402543750013979888910418112226927144845045156497983148122306388971959384977548800289080838038240949549824954956444790849815 (-24496772700695590365369/6287110000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1579474120247081056343090577783426411788806492532470800414575537471564546467859645824473093217821944306449948032492675114696535461114090615757031155708948592255057236750826659257596134589011475589889145403270887665030416550531510582553949853548824 (-612206994296653985843528241/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1049873611695374830426557024662015456117480209842500694912472111800735384491019018388686785417183672157064771439676712736859389216410193866843451537639357267385117594563488797667852579537553035709467158684920370306407232439353889869343729969344792 (-243896255878132180000454463/62871100000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3050628298833302267346294219236975542702251196693680411583881996129133564011272998064406623921268965161491548371615246931135265678862689987937956992325919833578874389649879860954147244539645146455536586477749117876221688516933566240174883951505539 (-2365822605516646228901979/613975585937500000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2974375959316790954258322357346909111378396139362650394174766323493298817000208757878229181384688012549500698090868515579390469289250454032622638584426581177866551637849606929883991255060153205441331342100319783373242195400357914404149154287452291 (-15175270801534408104981789/3929443750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2666301450459993910426797627136395121004260639582651527264016673694202079184622745364243772314064147927091237475651296245453754918588880246695070096479757076848100270388988063064249886936822394043901296442193699504670722661359074318239044856545556 (-152302521684365943978266931/39294437500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2142197339320833616346265499161472843148317270797227316907046213823060249068132373680512528043782272541412907911002435201735455151076133431233639251106980540968403406716146049170833609160069700824612258227592561902497824917016310576570457556226178 (-611019344931268859595427551/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2156700843744837631974763076996014525239662766911310643976696818734237869279787401168134247359332042695858841553828281439462507640471871011054585118083026974431618843000243593410232838354804152470452330811311983573918599393273247066268056866881812 (-19178994479709365965595643/4911804687500000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3241749923905613273749421528135287578437365701898953741854235223999037989285260866444162889691783657640671499891795113969062247768548639665874729923722852465511564222463207041507618791927511104397050564696263293264920710780043049766909244603003141 (-122711484235777164712341423/31435550000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2613263021783612310724891985465391856194056725399441705181485930547986664828028840602054038076812884897136016389864432599753977762949102373267886580952294394591317374348810298346634613614768727582199771051737859124660607614922540135576949884031247 (-245400234453089583032348127/62871100000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2085261065504463331888008268310432518264462758465779957482210086277995360641977005607747822662549625377015073496477799485808462651600994743076585421922677892855394088779748086371872655107827409093338749651233507930230299523959823614484114971365647 (-245277990094397833458065097/62871100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2608008808739022759660649228056123066119773714159130838542387201608013177431692398746341200326818154273594163614865394511399839728645088541295383912923394669697230881761654731329005389702274157843074793841960606893239357525956966549249905557049615 (-76079559456582074037092787/19647218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2049852424190783162780802070540013239968284806729205511095683861185219285410745435624607662530057679483645184276325312985392313939624535328351010755449162296024600116681081019762312890139707440644264020409957707116040968149325211118442382081769743 (-152542025939371070023335297/39294437500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1839863600186775700220295003867397374229647610350075355167211555807469101250924125634962387081504194634975193554425975929019107462375851331429681585201631851289495327704176659587998602617907852346371520352495480089221201143000747218900055658627344 (-152925381972916265511130407/39294437500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2123298154757404594239426219830435339688840013944290492302316836609332314178342518559931211723311977945430314528556164408707007654977010347902694903833861330914883211662233926338461007868166241073669298956932390236848612411175672392686085741236496 (-609796378095726580475399877/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1379134955004706132030075363988778056996719479600709456288816643567142044310274046747270774838285562304633589769767264542035493015770535327540892744767720529969228792041655350163636142923311395699871852010586660563066026837803815094628438045860112 (-304316201892196277212796157/78588875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2130667066066746900565496853428154504647690724118960972872666670560285464733725850087644220329415062172262501999476282931498938758330268726518082551272867018684525257859747468674132721997960110342079245060150826788949032596669992695278984094327056 (-24392265905458813640631381/6287110000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2479887860328197984062007287335366201674294671865609785414808282175452681343027892702113332068809606851393297180935781149369681720884182653840487606680746280129851366240348712657482415575934199983609784760666474661596102429282558753917073220272389 (-897363998980205693965461/231143750000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2659894113716349544476657020982124523446826473264451288214556043278792106781755210969407231971115655701621860888602091290351166094732977231312379155977872879972522548460111170794801897553653112341077652962460071278774575931664762410430647818645635 (-1226617173345038394945098433/314355500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2263469585735806380584958081093545240237427826447882912716493677435413496577574163014892695991410339099484659138245018909923990867948917606814807101442033622853281876374025271684137479328107058637718195865881999029673047450671509883848344509268099 (-37760171916779212985172489/9823609375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1549724695713993595090390141254384449488647511345630866455569256351190647711012350003307278332428906085090081203109215705638313028317892011461051838887555729531367181511327579969281203008873882349230198709442456077406174638550146248824130146783510 (-304079945840347365415702971/78588875000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2713284149919408875885067765605759085142564396495019519615696639463370154331387578510216829961659133503850708910619004312741509427063250606888487059194229761708932512287775267612521348686162767532548496823465639281406522039877272312572871680934167 (-305602688970204942576962151/78588875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1917375386976228459958725948936575207221216545015386932148700766938486794218354283270594930143475417296468055436110065245141204185057593379195611164918429723701143319965473608299144663158402840631708214081430072178055373431350739915304613562962200 (-30506966541971065134283413/7858887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1535774428112467694562467041308193660599971215594541173561294751687320044707462617800434887591285063159955886344274497063448579126454542083352267685001030111932753588769763911009536299608821690980473818791452330629962806471965450650148183045407000 (-304566592954569977985746511/78588875000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1381405205543650891465422829704890643123540247099765539794598116519838102166531899611393238454607554444744864321621255666899515486326503939218147581549395184940091310577725801358072928364742145660362003465669887945388401571912721017049275116126469 (-60610524094665255393442227/15717775000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3367960720603800140390401591590574929160084335820392198963294591422676332747032315781567910701193920464573132835974780036564410230528564983108316690481835227413556284393285503522623819230031151784711077637094226721079381688919163800176037252567322 (-24388369938542494400127/6287110000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1946869603675670498841382319834005661428730460467971790901690423717824368493224519363106810125698776818932607717825474974059270366248682269365548515308054366807135535582712586048364147298735590300846333027696671266810187373396715413492170687250561 (-605118972611493550613365683/157177750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3371867187278075598654628455248669699104475169897755188930264525100956960193568646987499955014565430869207707228667041531022804931538500503900859355662573883240660513862794338984128352764092247495543779470113755988428434474243967136854508695363713 (-7630205616633880662654813/1964721875000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2605771481521340260169804692816352862278433706748512489758485140714967191735567813694715507351910705228187374891272457660328225967760214526860054396352696963200289121425411582907088719481897456624305778975739784205220246514106622195527842027147546 (-6077556529494199969910433/1571777500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1798054758988648075943521363134621898275797981389200459473889141709273782103342354853073456633668030400915716254767535646879442966680112471396404782053009018929845256809209037970058658063258812439899015440285214039178455894716436055854376522690689 (-1205928024193073457580166409/314355500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2038179622128193277849833640070131941170882282746846009075350003731010849481244593963759638559772038810297463197251881123068027579174912213460761604153201740821090844202285388515440492816116921150218843204242091237838619446055082639536831361560849 (-1217511646063498937960061021/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1542182337888602670427971234035292345757163133313192165828572244094825355302104626106173295150486252974967786537326557948212317527964309999003884536161530097559099712294409118749028249176105848185198672598326638653898759193416482552249307164901650 (-608663364251591887027636407/157177750000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1848301269184438041887048815076111622290122320153796680525790146627797405444437984146855847300519215412965127320702342439266436768047001260068047825533318879981512689566193655142674710119178786350984086614865647098425166461274404845212247697236241 (-306713920632531547515984567/78588875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2488117961329706098096485042464973153288746940584929063532924467401282102540038148847551660358486265932262800731681617489082315868914793311061325119982120498945799196696586029141809692200246835280826225763511051890447944557578148676054198207426834 (-1217578967629373522503674927/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1240518187219490008064856647094708992325079332848540496833005518184329280022274685124212030852981527047071600381215841832389688283549403834638016402056965504036604128735171838757762976284643626995034388630605750928751390555522998827759423559733522 (-60779956670737920680962197/15717775000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2259403477419112692387407933291159000791463956500503453384501972031918451284729582902935039134256747496967493157952160268642599447714893573587141733279250261112246520735224978703414118458893557395725909618366327079149634351365687246975245048029466 (-609511425882872467181572269/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1714222267549315604146792635568656691262468205734708429000754207711074444345949192322048655341237727325449529827022586291036777342789396649934490414408097843747853045651353257590423053859735603502648473114221947263279462726726551021759919122252058 (-1218519941778227927581825911/314355500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2136231159453946199624428443698820153150929903414872086172502653945362627213269299820838869961884003693957435902883258999061047280076552273131957527291029280629245909622311693294255437318743721835922963837795436943684687562910657881720812376318234 (-245471600011155849009909153/62871100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1042351544429527595056899456166991093172251469382523897699916928180974967494667962922190487104224395776247190636458103602482145491306433624592701001446400763549765904705587606406721206907334899455692668197234379316266780168485224898923321466732674 (-39200165969142880752507027/10140500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2430250275294173867206924789106779663066178438706793439219700244292802873082440415050245594018018940151301844145136903489688752991240827610065325005593045705545293503217315520481719718411398968161544187842322050395816751778306854951764233347117338 (-1220450164003881587141919957/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1746514497711291428337265422807747436180787980319711885249269801982706356011396989920582097025496207633665689781175620983747696540826273911425168543174751224598145850725785865488245119064559281442318158108781610048152648054136109016012118244077850 (-121903648723695046162500231/31435550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 963297753255539620686746060821143842964711263284194944685243638022693830172189889425627006353835997137029314671618835855706115377443604151015636031814711230738301419979708721486201061186005331006948632165236192462204760458443226744722685478932609 (-121914873284524069534562337/31435550000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1190694835470873949086019383423181545976549022621221373048155500987570165470349492983612647988709034130311457818800472408228466551027511774719288554435816028876622425696133668708621416999542406223904290691038076678036715729774792547566033260556561 (-1225838802445942357756899339/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 876919304508621439032574653963952882651456742861820211385109508101590719917471262537374310208162217700523199410902704160182456761631130069938892212743602069386555884958589979427268782556176290688480473441334527183549508828358385699733214204965138 (-1217828434659905459685863517/314355500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1037503897936823830679427919602009339483353838169478502617886670704527929402887223514792608535526231033048628575212533949629564469086843813464409136834165502341475577311146935304934512334521355124897443154180899411855722585376149292530399911371025 (-613001122894998466564842957/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1131043533715341172714395460061251043211744523198659921101153607573830474019071265387727653240537852841855333326478686325676129093407728438098686219458975241396596251650507890826241814562934342999582172938808382085284298289657662115831147104698641 (-304317900069203847078327591/78588875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 728359667655245532699611288178058756123187194176492207642554711899705912877999478842693166869991283004229034962363372290056914802982227621186954274153411834571780133808899046515376703397302305988154313359769455636427481206741363281806794763350290 (-1225504702759695431917855233/314355500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2940179255673218228326001204420761918805543556212294859814035593204716074891548412270230048068514188709204113573608786489280389988166433480825208963354481791853256674796702869984702002482084531271684958632666890316134948582779954510604908041261322 (-610524202008414665893263027/157177750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2745363029666463603605650186639776973086155365463821734948209724375976398513262118669618191287616576908065399294429202287990212117935972183008272389014684570461051092928258988501537331935839105725209528761929067796880771483902544929548783163707674 (-243645348699565123995981807/62871100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2427068121687670377490594703808982316959846570183384100773210774737153855641374944209561262460008090611760090973001473833196463896402888526355536916565033153710336155468519408287203533861858141044121607295090678295577378922483790563509233052332161 (-30233574957805040194055913/7858887500000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2599021757864726277409737178759434544864552596216941132389448619840186895691737293612108480193427422668538258584882562759395106314489486920359063473169667184635228418887860037145343069433669329099549668091792932906429137184415367924738233165074699 (-30233203899022575805524087/7858887500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2268229558257490361053938569703783768743668548409961454241138396373844749306725248728259829097552374634535366031455881409767548327521542974985678783049623987148477320601625517186106641213920226596433438431710538746049599807365470070685701850820881 (-304103841915696532331471829/78588875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2223845040203074896845545452669153411749281716884959689678012406944505510112025113508756884526783865735882504139413425263227566197431958090077720810633035454835598374076906115819210922748391952736631549519588518235010495348133648749839856358711570 (-12190751057199455229813/3143555000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2142406131522763265908004934224773194672124958551803624985510644690189111290935402634037429160332050076582625046078574868684383065307516658685822906049742262111595306199065188758843916611293443590258692749942794127384851036646960588847373648003354 (-122265615706661753684028867/31435550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1312008991398434678397439153120412239989168479221976625242399942130440397726381899608716871771044883048680768138207419673218232505564740499909456881140483515521524911373415526082590686133832955907724245646717021025249109692047534867607086192971906 (-1199849350692623678757765813/314355500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1503341440333322647874541858512314714624423333580510137460023289343987366409912119076009065545007263441230201903723354097795606547069173138043980858897031724349364775979687156622264457592998516007160138514870842542978761325193259627396785654767883 (-190089292144054491567/49118046875000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2540798609356672991138900033073828766487205976759774161329075710891811902764144846624778517475456924383973372097519177989387683012319775989529302654711982065318097055525665593713500195728334427159983638933082768684946016292292147280379170099642650 (-1215921421862204723664139431/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1782362993555159765017240586235709617344221877776918856117021655407891889928873228029953060393997316907403061076132168785323224510955642993294560331889916336249689159619781266760207098695546994483890942709794655506695933745313595482686457791775002 (-1217472958957389962275595607/314355500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1505039726306127996937610990541648980475461050789255026569218814917106543246523092077663405283034242597356068271566955481563690361614651140955519775189789706096422683573816794407297294654017472833141868713200603404214690365880692581992333824843905 (-1217816350830150376382193789/314355500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1437064815065438752254908908221548931863386921024291008460053070684088701524561089971611913326569452632525383462126352695663326099968228287762145160593310764526557286948611992963696970604233324701254050018011104668583594193861937324766420192182545 (-36038561245318789348406793/9245750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1109389287079220409121604492138226874094492251595178610594159267085860655385531322043856730266795138104319912547545515157878523623769558762306591161258306689766969629895408439025260841638335529954433406862684985882326333224433059902864932099645714 (-611548482618557565555552723/157177750000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2844946230744994091446864475471255937870410825695700235109094917294808514399754170301375318253108186305010489401035267915322912557124311306641681521015865824713290202214003366040308837294813144596258880823097491953656628536576729583128194922152218 (-30333142215985884223836759/7858887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2752142524965643519488911007375024906147895514426410058856980301128844701230538510998974074029412582338137579563075104526412483433864261243749199324773723926246385195408879599657906174300059299540714530324968207045211168595974461124351095942779009 (-9418332856326048540394233/2455902343750000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2452200284836096653571062884853698525190597511274378905305355759147102055582479613571377307985236380590900593087195221566217147887674746175301784386593113592716666344004322044941564938918057583793779386646464896276083902466971639456719092441776394 (-121172374876868463175647219/31435550000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2230916339274487132397539627747784244336681554214525768184326608989585382159949838718476500403453371833108580010424072075975376475635593994567950662511743212074712560663005289119893214230376456667931186416430489675837235826792105606783862729867393 (-76500330667286607764161761/19647218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1388640261672639051758954471698441146480155826968772692052410697777973966600282142186181913198579607552559601402599955169700575304275638829617277634338504095770690122918575111618173712855341720700343423389192741294397766701716927307628469930524946 (-2881170448955497666685787/739660000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2097573085310011152668873089047710692825562342889223773067664528073636492549708520378793438367065433001037302100660950906711804317359103102530562877072853278487959497627803193685082626745509105545476959949198292406331239439631814493901408261132417 (-151634060929290549591259473/39294437500000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2369403757998478399342807651605050178070632511998947281719581224557278263012631210590332575040721602354695308758097095274668140363272305635114900514171921751386003747974583478692356968026578010481019015230741738051561723341008247222224522530930817 (-30518070045569881333734663/7858887500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1955432870976439480807512456392767380132593640042648404514602777675800736844695955538745980936818806861923738180935684213834416270427456525340797340801450405252087820773987694833875427016037167861104890296952610221035259803079272504411629108281617 (-1187091554300599705461177/306987792968750000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1698878437025180599940374888768613195672176567362110385394917279085768865300290697294024141403056688093963106086511021597036218573524829222246298039534731491070223901880177807394069118652332268079408715453605627979144141973584035453955429082169618 (-12158006698240586416149/3143555000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1358980334395767758516840347077202632706717419256818776282193359481200418128577202319404700851624609818618181756895386817935079864753887324848902973738013953619352825475768347829425873534096569257232977475959450872181009172004677624396933446144129 (-37064928008898293306001081/9823609375000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1946036023730765833846272589692032029729712930041511204204283764048619560072935612891638273062968614088277877389524705362134949466803967010512697430019244803781358288517647653661274635868458710709959359913412500360898688000426503152342879849148545 (-986051214225622657341723/253512500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1385652261892630279471883308502390718029534358192424252649454996888514072198026489555713375160835119199892541006740166669539751416425396312135319279879552773300803056804183904090266535727805787008472252653424789062539453828393602778929114754302225 (-8989574176244024678896947/2311437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1115068820466288525427072459588925568754562020529701401886562039723120298076658513579040928167888144746749164597576099048803374196793078472554587428813711305552285383056724483230966956570601801584408670789325626550150619867619328898301424464974098 (-152236177419645704266451229/39294437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1360584747227886141752435133960790415790692307956952602135304697771382856472086868670596583284185045513247639235014488742240298451818239925193366596131842317089225801334970543887650718461392654518801162599277235383773247085456031138663428811878529 (-148262468893853001900097833/39294437500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2573452188597661941006145900946458259524959226649651729268992165250496026305282144405220630684498903459728295947555124444110734332780263787755670757162666948935749050655714035532045194765527358010751823702932946758245495161376836478155603052896538 (-122351946644325358297625457/31435550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1986245687529982898025195838076326329604226478629628089925410033381288240984802901596513129208755765427116310824869862232541884747456035143962535015627811384241002151574774019000791015235156137122122226065434582497312143804470244436703950445297793 (-606455738738915731198461141/157177750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2033990650436187414564797214482772984641060738010802146049850346876807572462962291412490024749318568367530686283843802776827979468603195238862430532910681490979574343874948164107973585955044556986993368024365171706463951447591941416789967580688513 (-18722989875398203084603227/4911804687500000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2214537247415784282473368998673136346527783003551598308715519752499792299776407404937363288645785231334788590267865426863403951638763952294179212149352751551013525092563046959677344499315092876017823972461919310594863063723488052136748328772657425 (-1218610995877763197392854511/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1610827983659217621193073465306959041572164011868256832847654240969701239797502493525666325988128634607884559204289293304185659204727915257102553824503074491081422903189221834692312777480843650595419425551031413577807946668798546826524919245660434 (-1215413367864227703803666361/314355500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 836266816829040070804395076761567382465393365331383470545620323070118454907101288095688051565028860275443382747223241655207247824096719419082410295180261406402196822405184148001564345835852261375334861755786750373805369649696253467731861561262347 (-610530127460258129394069321/157177750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 345935755994582932731802612025055505250451144172638952086467365335781801550670394208423453843755485090884016047811004199924843410819327841268236755230211711702090315148043622477050176852295929549312873521078792883789594331525877247935733615071361 (-120371282066534344908024639/31435550000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (20281/6400:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤765) (j : Fin n) :
    Fin 765 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough765 : ∀ j : Fin 61,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25401D8000N128 (25401/17401:ℚ) := by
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
  by_cases h765 : j.val<765
  · let offset : Fin 61 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough765 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 765 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3383022176344861460754180428481765718166862451719824558522203500715777031282904089305526642228405019449310139579001651115278617093202836959335431451742932210240289391847979102827290308056770942249803846396235886420808977858182186817924195302605056 (-24497434097379185430831/6287110000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378196200899064965050947426091974671032324343165445866133117786627268167312110147229222594663901596950108051820823015773770943691889809465245466050090391087671837919775448470165599694699774496142964952520474967936738546940317804196807568648929536 (-76445276415524153007206787/19647218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382826876453386196112176442532678979829625146915734201647338213765221376864928901085362636612120473023415428934635488904499292259995395910306558371725407228017052679533637344044799320658865431573846595314192581263708288585372868795036833968652544 (-153100123422730034388316191/39294437500000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 765 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3383005115604808578096796171122162667212535326004558104426077465146766498819871965351093417132891539825715139516386570472236253221731668346077769363618164964739529062009089548272369461656433265458149224708838907194508380586108773888109203597041792 (-4784631025727858994292863/1227951171875000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378183594184277806289419344444275166659166609119759938355610339635123183815373081060226889098702134352988548126286664765579242085406676626888021871433433994454862513554828971546946849660628937867043735642498434526939110532541688601788156024025216 (-152889978008524152750897771/39294437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382802913276518034192193692245155113524381852965824235087328958997092901384552704929398620190544237214326033290154669755464798019161106132760189333364612562359842224528565445649806081962344530379454399428154596281231757177725092242010287342964864 (-6123961605608458286552217/1571777500000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 765 29 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 765 29 4 :=
  .leaf (decodeClippedLeaf 16 3365870636689200703290401183439106414066354499951955643093715381137950555226754921567692160640382524517855378136730431162170162547530307008724961163504801258088659043903600520992466038076428724573654078790848793882839725639429642042485061629870338 (-1218661771658764661757/314355500000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 765 29 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 765 29 4 :=
  .leaf (decodeClippedLeaf 16 3387576977188077861563587978501289980292429555781220271261491244835782029998444945453452303589301262126483014925705717967822419263783834946599461609844234343810884071632704182875595355935258629758193997966632593036148960174823093328757536409354498 (-38328776705756136700713849/9823609375000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 765 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3382942863438814119695446972201787490719849412397932412110595674730365097870142874739108920657326434789621370713017820162916045002006028454129401363822115681706582163546476269438494623460735107235250210444022440720855499833555214379034584360005762 (-4899372018220878074907/1257422000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3376627550503729845126833414634599589446601931358136227106292953123878714701535166301880053903004427233872472283676201822220809954936977026429561379532595548958682200054710040936153473623568584669936312721526613521722405046092563224342633252069506 (-152819555552272664742481221/39294437500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378179374581394721493241259132119516370825569099351236677477836811979167876780095647827276917601840752235973328918227249551061118913662364507670968904364164427722715895591439182394582040350405101084853949625292919237807308755255666166697163628674 (-24462366326662510338099/6287110000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3373477877420655120642767032383535550196185835087128281395332985311227166234702241811301441908977035237141249018067851480331779077557493545530340432311157355102607272341622298616928635931409058616861966394864527552602041033494812090183700521951362 (-152677006428185126284762989/39294437500000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 765 29 4 :=
  .leaf (decodeClippedLeaf 16 3354131414951595395337210398504090867386272020554630344798948477273007159031756091128360539934382539494139596244831462582722240833887204133952984023304197522006416879993337851971751335130147325984416187814592278877237472972260577821751989649887362 (-18975178023566054413414737/4911804687500000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 765 29 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 765 29 4 :=
  .leaf (decodeClippedLeaf 16 3373611524225557643043855199730860529406941736249123116174701276572437991620465804317867099604764277526078084336660832875052596376696074015264135801424336353162948957058477822889933322261954177269517732521566396193642048738840944270268832129683586 (-76341529648560709425118323/19647218750000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 765 29 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 765 29 4 :=
  .leaf (decodeClippedLeaf 16 3388137741573723983266798095649448016102891694367755752453715211906991766462502877990779684820456144179687980400547112914530898457579833449420587893110079769807900446970551293420226282105043805184377594098646658903224497211818073340535765884305668 (-30668097268628188619311587/7858887500000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 765 29 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 765 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3389037637005917325508036954927065605977429008629828330379502509092526072214149046384814714827938378785533618032433154335875220274046242750741396187282139493524274153298528630739352870830918625979328374642823480315347033279035468206323130106216708 (-30676242838796726405064087/7858887500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3345147307380545036516306335682252437492534378182017314048759787585363836449245516162652612945677572784542901298608191846786016182979981387945335814475304084728133872287102819886635464019451086261759843276808062001455128147633859594767395392143489 (-3784870492838202159667791/982360937500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3111212054685252141874978930624263695320360365722251871381037667051252382082692070068652280563775998971589406187651922275442422372015806542907589044751713968666376434354170628367944075897948415733259978283630368054548059233809606766732326003900679 (-153416342749345501891637529/39294437500000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 765 29 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 765 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311723546425627040535703632343353434368068083819319585730646632657247066159763499755975395251631613696716771572279948206020767127137283571755460220207238823032814447380840692176951511985602178051661946404622268611829436859156097112414208886984834 (-29976425695019560537029087/7858887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3298705706873585979654877234692137281092726423645255956781204792218905492461496439980103721336101241767665733923602053075727829324508216344128397299425482024765021762388086555444046556363175000443607078045693494890359708575950785216985363083337857 (-3732324226284020185149303/982360937500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324119385256350862945753311268387859516685596005833291541411177546988361156932456596053685617758335655291861099337966716774898613305483783153298659231926199338954549056808946566124897383332537629719124172331501757458537306457213286021547792281729 (-15044314271091122173394289/3929443750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2540333124646009248342716072036392472074938746972152404802001438496296778636648524333533457863777425578974864283177400155051607642780815067496247192516958768318634250382487593423169577285214825336540498354987361411181213661728846141448548366905473 (-30519572229919329811036587/7858887500000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 765 29 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3364868585192140855904705435030329327197708214381208761463661272236456762961239391908380026563158937450655066446505046183758530480488269208476143189182287192043396847972276808411919987110293891444851715857060212944124023603450454804236918945841412 (-76143686651435109843334641/19647218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3221099656239474872022110420540433695430667435987112938937580817365350775129729490355838090233131194880923225144376315800670953108875487789951886806502813189964563232280950241046139410057232153279202048277406174084263974884048111615123948864364673 (-6007523767127599361884467/1571777500000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 765 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3313458193914636445293696721031318103269372458257376852978699172147858877705293537017485296589649943551122153395416933739099447373520066873119075720883376845132447907815694816023851233735977036979315870406873247468243673915238831623393703817478404 (-29992127076657827295848241/7858887500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3369553750926905687809052700327293864489612471870243491684132086381062905732508339570166878585760146398598432021342429541206117372810688427690631551011780326808578245685520508471432891564226034457012275973554450993216006569572272896778473671450884 (-4879981116330372618081/1257422000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3303666032391433295598691523160377207444398515402402233207114545686925305412619643671112053106587227976266546648741661915850847473510824519120517056064091218471130642427603508084398990163946657980219275496489678419317872859950100548482058163122305 (-149517460382499430627191369/39294437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2637438845799548069551224782742829520231111286244234365463007800835459201694844808474741878248179251537165480112116797945737636674593217915575271039582054121794794829464900988180373430281923612832744250801368892806602192442007993889530311061651719 (-306318314202127694348491923/78588875000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 765 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3297921069112742337806253711714788605288314363908752876284590462017743168472299180917843830855701807962596123863859397315026660729528645850380782617147155828316327297105091709914311355976220042284297009759256184576522527805984812457048778394869889 (-23881193302588193682951/6287110000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2464758734659415592991830507974476427279740221453336293678593833988595190989139637032398503364454114957373714155660937189303615086004347525564911580970474211967191706849065015999013353371597404675023360695163055019496110620132232213769251758215297 (-30503953556983491240706767/7858887500000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 765 29 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 765 29 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 765 29 4 :=
  .split 1 true packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 765 29 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3348076519236433174898605532801279003906324637058223118022508437071102417456013639692699305722896828101516085262799537884781954479690981813165442772687513867625207825041267594837707934098704865227540006484030252731555990821969609800853825251016964 (-151527393344170270172252601/39294437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267911227359732874821818913883521277132073142101981999253920061937514609643460442296471408387356190648698614320623114962973372341473076961213404346397360197035174615975830632286735155389208231628757838518484344854654889981895164769254380020502657 (-36974816915415243399353643/9823609375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3294064404171262566005664737707787237505045531420412959388245953642333265355003473582101817131847669052031016809115939965949296273765110553522138822028948887246709397594605584462778732169608279729558584928024563979140876412376752583716738352095361 (-74541455465424463280600559/19647218750000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3332462634127766156350505428267789263931613812537976869389066128757166601821895071024236001046458072863190157704177429238407764942437623265210610765867785125020566622785740896955343157022360916294028011233803551914860872272817979662542584211411073 (-76652356941434540243643387/19647218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171857515717637700118749195682723514138613086609589691005315487171720489722499722914071955422580808020885508300384179848055776299108630051103217738335504451461133898680505435081298183662753828750833089157528124362461419231753521692754596987838593 (-1021621887364946687361651/263500000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 765 29 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 765 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3383459530369637170366794270551936388045023633100259532661093779726567393572359567309295726324914299305915569419197307138772630884744799115968783751219199781596199013548966957203544819983756779270052603444853510854948506975879525558601369132040453 (-30625751601338945792169663/7858887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3299408895880009662558233131039231196107519813204047851081325994179346725832660633001120092446541570056014364790336399889478958573250950605666784081396802791634611302519695398421980073873390992165078593003073580441673850248969339854943222958489861 (-14932478938046396764551789/3929443750000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 765 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3380299594795599515813800041334854779468210635869241196315581232792168020893287189709309490423619784326233700563886118216993325995895774071643853124403699213732589221233319184862862331773414831364693921256126960689431091825082111140980930524315919 (-30597149474282878411220337/7858887500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3352474621740476055554174952675854435158995858223412533227592825129303423884069497460020207728663421150158951063121961694283229428186808085617244828040173986490387830164779668196566254835499009912391569103167184726173597179521058096133331481694337 (-37931610767037128070561639/9823609375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1342161570335397244722827146502983292515283855593208909769853276308269976039941804971141782406418070231879976081115917479378003347990940591673631377738865607634544164781408225956407495231923926692228643313398923299190679340314247103513545740169488 (-1221841034046937300865184453/314355500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2806212281889954042921767586416555353471163113597222068719213923357232475653066254072825722659254494189989108967608679798871429458333072249962098092414356168717594183465095717363029426204091953945427863644723517439768306875722199328716593974575365 (-30500693298097469778440337/7858887500000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 765 29 4 :=
  .split 1 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 765 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3383876984538839352193069846934202551996429332818365020267492049191495538241040869566807855276085351925316053695736853247494777733173765338102550886816493002701883071702809860839781119779953017380656780974040058303134930126346595319744698259759372 (-612590613662085505126902993/157177750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3111783237843449958286996749699768973430539961262343105501016804014564807411163528571988038340070543979661864361427958208233581082082455132256260013258067866644764254130121541372262075554196931357324871475903198014177297063768964764612886865752193 (-245414564302250651278369209/62871100000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1881693148695348962089362449343605075016707694081718117095858309092257011249991966991140834654900806255572139062966113605900426495555457215022346628943824755067455821166314602727132867616328777258875742971603188651668786591652317701698975746457873 (-610997629367633397006114351/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1509705330795427613799180068826626135790302313896763844267314521518706366602195552675580171937561775345790050195352122048175747502311557417008566676341312854292551372937603628420925423480807335920020561779735454828641675353105121346675285268758802 (-1220148637889351399590258227/314355500000000000000000000:ℚ) true))))

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 765 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3343872778934335521280268062783361272988574318133470049410169029983843811652455236544790271613946359306488966465267582090492554336487754545780074690394067772147382037575404032374903186224302553352160809465839249476728671985592262785803546622898444 (-48427883991296231870141937/12574220000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3294157001012313294440012041529583414665096670968951170356345165905555248907789023074822141873043762539796236579960348815307062292740737971414661657405203047199299198358330711395536852906464010344897147160283184363641689246355826837200062613291137 (-1863588765344204682898089/491180468750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2811396506829930281348046615066242124722870079211596065995819711307726154876867663200719876479397142335386114429760567040273957228219312365759761640788821622046960586096945420216088871680240355027677988327990606940899924672724362834249581746524289 (-30603395884872008214361587/7858887500000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 765 29 4 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 765 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2584278647718972024198450120761969649434107963142926395781293723230899349410980139396519229277353644463581114780279016897669410060509348732359167362635127166364965245709279519034165857222060626408120582030014040400514897425533555297680247597400325 (-152250439999605550490090601/39294437500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357769103340977155276840853202157411412531248960451952566870469855654087929575369794029613870465803267083158476955433672904324668065843759647563044261068591783428265321958511287410352185508728745655776365215786849483674017251330287660719392100613 (-243145693119959012593346649/62871100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2604836813435757036254455338652111363734071467218583266212812865924937191488522261390550731111006284690885915171747161755312833157699062905124056420163009251488256748432294421548965932741997021661617610458554336335557302907872276444132547455807749 (-245454567944960003604155433/62871100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3327845398790036004276618077037723975336575417123167163405052291089953714024697331680396890303946975012633388614941146107535079164844776931531292964538881949934708592754561895931295437980022940238892799424643264579178122224080181708886070255702277 (-48817564455359378056700649/12574220000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 765 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3355052200022755192319423721530404989950951677497951255556986125551485011978199329137845547448915172533929734588310210593951771179776542074050354390749960393364876920576020375416358507038478692977304614250849344087433182527537346215653107526689036 (-303686195474996929851464763/78588875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3092050785898293366728575586605734894917837566243995077089536316277327905379666424758846253110677637075956633112576008355487639458009084677937959231044716921955470855981731246073516525331629916181146744364240601905695572762251047018893087249850634 (-121830907498144978146582243/31435550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2020466901335983620346168110885213058833713366294567400524662270837999102582740970183668631504713037939527337317744160761425358283691734147295970211533688679532572670225691958879795221154223901570749006391500300248981535599896396297366863476072715 (-244354581180895561475186013/62871100000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 765 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3293278985002477612373877576334565019185266163222673290131373133404127913880296737260878054511639290460280055365802624734614629783457537518367072257817378354079638788177810336454721181211456708781457559140492611619017293882414170770106325451428108 (-1192378906965450940628591907/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3382818463294551372605310172639975785079179745680599206724015971871611393674126045450143532187321998978793452215089380782686252580131531622611539384771167721582065843702904258250929768637540518604395593296407732801968245710187116557358724661428492 (-1224797965956440405169798579/314355500000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 765 29 4 :=
  .split 0 true packedTree36 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 765 29 4 :=
  .split 1 true packedTree35 packedTree40

private theorem packedTree41OK : packedTree41.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3356334438360652412649206419194327098129728034762695964874678372127130048540114101809660594716604744652144151183210444796325089338489794788537569880982993539844657239962722001557329051213705459321394203633196064706753087720849468897975267803365507 (-15190113110509775759913039/3929443750000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352606549447908234599776930767340594334496074428249007802584002835635274122883811454268971588926897864119036153761223663123124415822320479176180298470785056957272286225936599859540003502170010879004922602863419876457195465239926628083191899562115 (-4855437216701353759521/1257422000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3385699670655908068102482019353401925670782119702964507242725570360844435504347520506607986247754377350924085050038914516175319791401768532876256278088992418288231085451629406107465786503596430225933367740591692513335485662494365740401502152855828 (-613625377732513584906049881/157177750000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 765 29 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2673334147979103378388539503804575783852018099900227800844133322602206551521537603028977133468016041644037758448743530521862813158039777549439166449665135151485623507479672026329662772512855899224766183596219950809665934498206871431462116107583765 (-76488719500337813046949029/19647218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1988529248050861675261065985811863299428050377219296276062497987883611626157372416985073266598794561835082807979946852267384392760085216437834035133298524113329146025492375636877640820660268983914301775770302123342353958160825092639807689195356438 (-72074505759276550756445637/18491500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2292373631064075159645706374240231261474540259677317352870044092269304689446544765549149283136084786498785347723536874973926317815384857490305431373989983282843000008231590964326778560542538523774586976719858383898070288523761755792079749317386517 (-61283302256149306387288491/15717775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1305103715467628299041604146049122638795170351843105607788301862992108537544569483136125677822909778777273759481326908316592119329703101332503889642143455567363329482353956053782861675873967427973166711127347384155122231333671038043712047293620502 (-306865259355638534799120837/78588875000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 765 29 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2753397622401044914179412368537174405592490306996408064805365792878135620842762851674933585274727759461090599593262394942203789948450122535203242290670856777711254535864369714081116163528763719331753089466026028240415287383159399411258979240378647 (-1223496451441623863088365523/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1929499478171880809176770729958906212660174886540442470328209475752192193584488763952222606333223860587198391265741491179130402543750013979888910418112226927144845045156497983148122306388971959384977548800289080838038240949549824954956444790849815 (-24496772700695590365369/6287110000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1579474120247081056343090577783426411788806492532470800414575537471564546467859645824473093217821944306449948032492675114696535461114090615757031155708948592255057236750826659257596134589011475589889145403270887665030416550531510582553949853548824 (-612206994296653985843528241/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1049873611695374830426557024662015456117480209842500694912472111800735384491019018388686785417183672157064771439676712736859389216410193866843451537639357267385117594563488797667852579537553035709467158684920370306407232439353889869343729969344792 (-243896255878132180000454463/62871100000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 765 29 4 :=
  .split 0 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 765 29 4 :=
  .split 1 false packedTree42 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3050628298833302267346294219236975542702251196693680411583881996129133564011272998064406623921268965161491548371615246931135265678862689987937956992325919833578874389649879860954147244539645146455536586477749117876221688516933566240174883951505539 (-2365822605516646228901979/613975585937500000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2974375959316790954258322357346909111378396139362650394174766323493298817000208757878229181384688012549500698090868515579390469289250454032622638584426581177866551637849606929883991255060153205441331342100319783373242195400357914404149154287452291 (-15175270801534408104981789/3929443750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2666301450459993910426797627136395121004260639582651527264016673694202079184622745364243772314064147927091237475651296245453754918588880246695070096479757076848100270388988063064249886936822394043901296442193699504670722661359074318239044856545556 (-152302521684365943978266931/39294437500000000000000000:ℚ) true)))

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2142197339320833616346265499161472843148317270797227316907046213823060249068132373680512528043782272541412907911002435201735455151076133431233639251106980540968403406716146049170833609160069700824612258227592561902497824917016310576570457556226178 (-611019344931268859595427551/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2156700843744837631974763076996014525239662766911310643976696818734237869279787401168134247359332042695858841553828281439462507640471871011054585118083026974431618843000243593410232838354804152470452330811311983573918599393273247066268056866881812 (-19178994479709365965595643/4911804687500000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 765 29 4 :=
  .split 1 false packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree46 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 765 29 4 :=
  .leaf (decodeClippedLeaf 16 3241749923905613273749421528135287578437365701898953741854235223999037989285260866444162889691783657640671499891795113969062247768548639665874729923722852465511564222463207041507618791927511104397050564696263293264920710780043049766909244603003141 (-122711484235777164712341423/31435550000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 765 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2613263021783612310724891985465391856194056725399441705181485930547986664828028840602054038076812884897136016389864432599753977762949102373267886580952294394591317374348810298346634613614768727582199771051737859124660607614922540135576949884031247 (-245400234453089583032348127/62871100000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2085261065504463331888008268310432518264462758465779957482210086277995360641977005607747822662549625377015073496477799485808462651600994743076585421922677892855394088779748086371872655107827409093338749651233507930230299523959823614484114971365647 (-245277990094397833458065097/62871100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2608008808739022759660649228056123066119773714159130838542387201608013177431692398746341200326818154273594163614865394511399839728645088541295383912923394669697230881761654731329005389702274157843074793841960606893239357525956966549249905557049615 (-76079559456582074037092787/19647218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2049852424190783162780802070540013239968284806729205511095683861185219285410745435624607662530057679483645184276325312985392313939624535328351010755449162296024600116681081019762312890139707440644264020409957707116040968149325211118442382081769743 (-152542025939371070023335297/39294437500000000000000000:ℚ) true))))

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 765 29 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1839863600186775700220295003867397374229647610350075355167211555807469101250924125634962387081504194634975193554425975929019107462375851331429681585201631851289495327704176659587998602617907852346371520352495480089221201143000747218900055658627344 (-152925381972916265511130407/39294437500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2123298154757404594239426219830435339688840013944290492302316836609332314178342518559931211723311977945430314528556164408707007654977010347902694903833861330914883211662233926338461007868166241073669298956932390236848612411175672392686085741236496 (-609796378095726580475399877/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1379134955004706132030075363988778056996719479600709456288816643567142044310274046747270774838285562304633589769767264542035493015770535327540892744767720529969228792041655350163636142923311395699871852010586660563066026837803815094628438045860112 (-304316201892196277212796157/78588875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2130667066066746900565496853428154504647690724118960972872666670560285464733725850087644220329415062172262501999476282931498938758330268726518082551272867018684525257859747468674132721997960110342079245060150826788949032596669992695278984094327056 (-24392265905458813640631381/6287110000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 765 29 4 :=
  .split 0 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 765 29 4 :=
  .split 1 false packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 765 29 4 :=
  .leaf (decodeClippedLeaf 16 2479887860328197984062007287335366201674294671865609785414808282175452681343027892702113332068809606851393297180935781149369681720884182653840487606680746280129851366240348712657482415575934199983609784760666474661596102429282558753917073220272389 (-897363998980205693965461/231143750000000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 765 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2659894113716349544476657020982124523446826473264451288214556043278792106781755210969407231971115655701621860888602091290351166094732977231312379155977872879972522548460111170794801897553653112341077652962460071278774575931664762410430647818645635 (-1226617173345038394945098433/314355500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2263469585735806380584958081093545240237427826447882912716493677435413496577574163014892695991410339099484659138245018909923990867948917606814807101442033622853281876374025271684137479328107058637718195865881999029673047450671509883848344509268099 (-37760171916779212985172489/9823609375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1549724695713993595090390141254384449488647511345630866455569256351190647711012350003307278332428906085090081203109215705638313028317892011461051838887555729531367181511327579969281203008873882349230198709442456077406174638550146248824130146783510 (-304079945840347365415702971/78588875000000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 765 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2713284149919408875885067765605759085142564396495019519615696639463370154331387578510216829961659133503850708910619004312741509427063250606888487059194229761708932512287775267612521348686162767532548496823465639281406522039877272312572871680934167 (-305602688970204942576962151/78588875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1917375386976228459958725948936575207221216545015386932148700766938486794218354283270594930143475417296468055436110065245141204185057593379195611164918429723701143319965473608299144663158402840631708214081430072178055373431350739915304613562962200 (-30506966541971065134283413/7858887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1535774428112467694562467041308193660599971215594541173561294751687320044707462617800434887591285063159955886344274497063448579126454542083352267685001030111932753588769763911009536299608821690980473818791452330629962806471965450650148183045407000 (-304566592954569977985746511/78588875000000000000000000:ℚ) true)))

private theorem packedTree58OK : packedTree58.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 765 29 4 :=
  .split 0 true packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 765 29 4 :=
  .leaf (decodeClippedLeaf 16 1381405205543650891465422829704890643123540247099765539794598116519838102166531899611393238454607554444744864321621255666899515486326503939218147581549395184940091310577725801358072928364742145660362003465669887945388401571912721017049275116126469 (-60610524094665255393442227/15717775000000000000000000:ℚ) true)

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 765 29 4 :=
  .split 1 false packedTree56 packedTree61

private theorem packedTree62OK : packedTree62.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree55 packedTree62

private theorem packedTree63OK : packedTree63.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 765 29 4 :=
  .split 1 true packedTree50 packedTree63

private theorem packedTree64OK : packedTree64.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3367960720603800140390401591590574929160084335820392198963294591422676332747032315781567910701193920464573132835974780036564410230528564983108316690481835227413556284393285503522623819230031151784711077637094226721079381688919163800176037252567322 (-24388369938542494400127/6287110000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1946869603675670498841382319834005661428730460467971790901690423717824368493224519363106810125698776818932607717825474974059270366248682269365548515308054366807135535582712586048364147298735590300846333027696671266810187373396715413492170687250561 (-605118972611493550613365683/157177750000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 765 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3371867187278075598654628455248669699104475169897755188930264525100956960193568646987499955014565430869207707228667041531022804931538500503900859355662573883240660513862794338984128352764092247495543779470113755988428434474243967136854508695363713 (-7630205616633880662654813/1964721875000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2605771481521340260169804692816352862278433706748512489758485140714967191735567813694715507351910705228187374891272457660328225967760214526860054396352696963200289121425411582907088719481897456624305778975739784205220246514106622195527842027147546 (-6077556529494199969910433/1571777500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1798054758988648075943521363134621898275797981389200459473889141709273782103342354853073456633668030400915716254767535646879442966680112471396404782053009018929845256809209037970058658063258812439899015440285214039178455894716436055854376522690689 (-1205928024193073457580166409/314355500000000000000000000:ℚ) true)))

private theorem packedTree66OK : packedTree66.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2038179622128193277849833640070131941170882282746846009075350003731010849481244593963759638559772038810297463197251881123068027579174912213460761604153201740821090844202285388515440492816116921150218843204242091237838619446055082639536831361560849 (-1217511646063498937960061021/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1542182337888602670427971234035292345757163133313192165828572244094825355302104626106173295150486252974967786537326557948212317527964309999003884536161530097559099712294409118749028249176105848185198672598326638653898759193416482552249307164901650 (-608663364251591887027636407/157177750000000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1848301269184438041887048815076111622290122320153796680525790146627797405444437984146855847300519215412965127320702342439266436768047001260068047825533318879981512689566193655142674710119178786350984086614865647098425166461274404845212247697236241 (-306713920632531547515984567/78588875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2488117961329706098096485042464973153288746940584929063532924467401282102540038148847551660358486265932262800731681617489082315868914793311061325119982120498945799196696586029141809692200246835280826225763511051890447944557578148676054198207426834 (-1217578967629373522503674927/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1240518187219490008064856647094708992325079332848540496833005518184329280022274685124212030852981527047071600381215841832389688283549403834638016402056965504036604128735171838757762976284643626995034388630605750928751390555522998827759423559733522 (-60779956670737920680962197/15717775000000000000000000:ℚ) true)))

private theorem packedTree69OK : packedTree69.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 765 29 4 :=
  .split 0 false packedTree67 packedTree70

private theorem packedTree71OK : packedTree71.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2259403477419112692387407933291159000791463956500503453384501972031918451284729582902935039134256747496967493157952160268642599447714893573587141733279250261112246520735224978703414118458893557395725909618366327079149634351365687246975245048029466 (-609511425882872467181572269/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1714222267549315604146792635568656691262468205734708429000754207711074444345949192322048655341237727325449529827022586291036777342789396649934490414408097843747853045651353257590423053859735603502648473114221947263279462726726551021759919122252058 (-1218519941778227927581825911/314355500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2136231159453946199624428443698820153150929903414872086172502653945362627213269299820838869961884003693957435902883258999061047280076552273131957527291029280629245909622311693294255437318743721835922963837795436943684687562910657881720812376318234 (-245471600011155849009909153/62871100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1042351544429527595056899456166991093172251469382523897699916928180974967494667962922190487104224395776247190636458103602482145491306433624592701001446400763549765904705587606406721206907334899455692668197234379316266780168485224898923321466732674 (-39200165969142880752507027/10140500000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2430250275294173867206924789106779663066178438706793439219700244292802873082440415050245594018018940151301844145136903489688752991240827610065325005593045705545293503217315520481719718411398968161544187842322050395816751778306854951764233347117338 (-1220450164003881587141919957/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1746514497711291428337265422807747436180787980319711885249269801982706356011396989920582097025496207633665689781175620983747696540826273911425168543174751224598145850725785865488245119064559281442318158108781610048152648054136109016012118244077850 (-121903648723695046162500231/31435550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 963297753255539620686746060821143842964711263284194944685243638022693830172189889425627006353835997137029314671618835855706115377443604151015636031814711230738301419979708721486201061186005331006948632165236192462204760458443226744722685478932609 (-121914873284524069534562337/31435550000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1190694835470873949086019383423181545976549022621221373048155500987570165470349492983612647988709034130311457818800472408228466551027511774719288554435816028876622425696133668708621416999542406223904290691038076678036715729774792547566033260556561 (-1225838802445942357756899339/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 876919304508621439032574653963952882651456742861820211385109508101590719917471262537374310208162217700523199410902704160182456761631130069938892212743602069386555884958589979427268782556176290688480473441334527183549508828358385699733214204965138 (-1217828434659905459685863517/314355500000000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1037503897936823830679427919602009339483353838169478502617886670704527929402887223514792608535526231033048628575212533949629564469086843813464409136834165502341475577311146935304934512334521355124897443154180899411855722585376149292530399911371025 (-613001122894998466564842957/157177750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1131043533715341172714395460061251043211744523198659921101153607573830474019071265387727653240537852841855333326478686325676129093407728438098686219458975241396596251650507890826241814562934342999582172938808382085284298289657662115831147104698641 (-304317900069203847078327591/78588875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 728359667655245532699611288178058756123187194176492207642554711899705912877999478842693166869991283004229034962363372290056914802982227621186954274153411834571780133808899046515376703397302305988154313359769455636427481206741363281806794763350290 (-1225504702759695431917855233/314355500000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 765 29 4 :=
  .split 0 false packedTree74 packedTree77

private theorem packedTree78OK : packedTree78.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 765 29 4 :=
  .split 1 false packedTree71 packedTree78

private theorem packedTree79OK : packedTree79.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 765 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2940179255673218228326001204420761918805543556212294859814035593204716074891548412270230048068514188709204113573608786489280389988166433480825208963354481791853256674796702869984702002482084531271684958632666890316134948582779954510604908041261322 (-610524202008414665893263027/157177750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2745363029666463603605650186639776973086155365463821734948209724375976398513262118669618191287616576908065399294429202287990212117935972183008272389014684570461051092928258988501537331935839105725209528761929067796880771483902544929548783163707674 (-243645348699565123995981807/62871100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2427068121687670377490594703808982316959846570183384100773210774737153855641374944209561262460008090611760090973001473833196463896402888526355536916565033153710336155468519408287203533861858141044121607295090678295577378922483790563509233052332161 (-30233574957805040194055913/7858887500000000000000000:ℚ) true)))

private theorem packedTree80OK : packedTree80.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 765 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2599021757864726277409737178759434544864552596216941132389448619840186895691737293612108480193427422668538258584882562759395106314489486920359063473169667184635228418887860037145343069433669329099549668091792932906429137184415367924738233165074699 (-30233203899022575805524087/7858887500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2268229558257490361053938569703783768743668548409961454241138396373844749306725248728259829097552374634535366031455881409767548327521542974985678783049623987148477320601625517186106641213920226596433438431710538746049599807365470070685701850820881 (-304103841915696532331471829/78588875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2223845040203074896845545452669153411749281716884959689678012406944505510112025113508756884526783865735882504139413425263227566197431958090077720810633035454835598374076906115819210922748391952736631549519588518235010495348133648749839856358711570 (-12190751057199455229813/3143555000000000000000:ℚ) true)))

private theorem packedTree81OK : packedTree81.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 765 29 4 :=
  .split 0 false packedTree80 packedTree81

private theorem packedTree82OK : packedTree82.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 765 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2142406131522763265908004934224773194672124958551803624985510644690189111290935402634037429160332050076582625046078574868684383065307516658685822906049742262111595306199065188758843916611293443590258692749942794127384851036646960588847373648003354 (-122265615706661753684028867/31435550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1312008991398434678397439153120412239989168479221976625242399942130440397726381899608716871771044883048680768138207419673218232505564740499909456881140483515521524911373415526082590686133832955907724245646717021025249109692047534867607086192971906 (-1199849350692623678757765813/314355500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1503341440333322647874541858512314714624423333580510137460023289343987366409912119076009065545007263441230201903723354097795606547069173138043980858897031724349364775979687156622264457592998516007160138514870842542978761325193259627396785654767883 (-190089292144054491567/49118046875000000000:ℚ) true))

private theorem packedTree83OK : packedTree83.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2540798609356672991138900033073828766487205976759774161329075710891811902764144846624778517475456924383973372097519177989387683012319775989529302654711982065318097055525665593713500195728334427159983638933082768684946016292292147280379170099642650 (-1215921421862204723664139431/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1782362993555159765017240586235709617344221877776918856117021655407891889928873228029953060393997316907403061076132168785323224510955642993294560331889916336249689159619781266760207098695546994483890942709794655506695933745313595482686457791775002 (-1217472958957389962275595607/314355500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1505039726306127996937610990541648980475461050789255026569218814917106543246523092077663405283034242597356068271566955481563690361614651140955519775189789706096422683573816794407297294654017472833141868713200603404214690365880692581992333824843905 (-1217816350830150376382193789/314355500000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 765 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1437064815065438752254908908221548931863386921024291008460053070684088701524561089971611913326569452632525383462126352695663326099968228287762145160593310764526557286948611992963696970604233324701254050018011104668583594193861937324766420192182545 (-36038561245318789348406793/9245750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1109389287079220409121604492138226874094492251595178610594159267085860655385531322043856730266795138104319912547545515157878523623769558762306591161258306689766969629895408439025260841638335529954433406862684985882326333224433059902864932099645714 (-611548482618557565555552723/157177750000000000000000000:ℚ) true))

private theorem packedTree85OK : packedTree85.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 765 29 4 :=
  .split 0 false packedTree84 packedTree85

private theorem packedTree86OK : packedTree86.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree83 packedTree86

private theorem packedTree87OK : packedTree87.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 765 29 4 :=
  .split 1 false packedTree82 packedTree87

private theorem packedTree88OK : packedTree88.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree87OK⟩

private def packedTree89 : ClippedChartTree 765 29 4 :=
  .split 1 true packedTree79 packedTree88

private theorem packedTree89OK : packedTree89.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 765 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2844946230744994091446864475471255937870410825695700235109094917294808514399754170301375318253108186305010489401035267915322912557124311306641681521015865824713290202214003366040308837294813144596258880823097491953656628536576729583128194922152218 (-30333142215985884223836759/7858887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2752142524965643519488911007375024906147895514426410058856980301128844701230538510998974074029412582338137579563075104526412483433864261243749199324773723926246385195408879599657906174300059299540714530324968207045211168595974461124351095942779009 (-9418332856326048540394233/2455902343750000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2452200284836096653571062884853698525190597511274378905305355759147102055582479613571377307985236380590900593087195221566217147887674746175301784386593113592716666344004322044941564938918057583793779386646464896276083902466971639456719092441776394 (-121172374876868463175647219/31435550000000000000000000:ℚ) true))

private theorem packedTree90OK : packedTree90.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree91 : ClippedChartTree 765 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2230916339274487132397539627747784244336681554214525768184326608989585382159949838718476500403453371833108580010424072075975376475635593994567950662511743212074712560663005289119893214230376456667931186416430489675837235826792105606783862729867393 (-76500330667286607764161761/19647218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1388640261672639051758954471698441146480155826968772692052410697777973966600282142186181913198579607552559601402599955169700575304275638829617277634338504095770690122918575111618173712855341720700343423389192741294397766701716927307628469930524946 (-2881170448955497666685787/739660000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2097573085310011152668873089047710692825562342889223773067664528073636492549708520378793438367065433001037302100660950906711804317359103102530562877072853278487959497627803193685082626745509105545476959949198292406331239439631814493901408261132417 (-151634060929290549591259473/39294437500000000000000000:ℚ) true))

private theorem packedTree91OK : packedTree91.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree92 : ClippedChartTree 765 29 4 :=
  .split 0 false packedTree90 packedTree91

private theorem packedTree92OK : packedTree92.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree90OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 765 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2369403757998478399342807651605050178070632511998947281719581224557278263012631210590332575040721602354695308758097095274668140363272305635114900514171921751386003747974583478692356968026578010481019015230741738051561723341008247222224522530930817 (-30518070045569881333734663/7858887500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1955432870976439480807512456392767380132593640042648404514602777675800736844695955538745980936818806861923738180935684213834416270427456525340797340801450405252087820773987694833875427016037167861104890296952610221035259803079272504411629108281617 (-1187091554300599705461177/306987792968750000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1698878437025180599940374888768613195672176567362110385394917279085768865300290697294024141403056688093963106086511021597036218573524829222246298039534731491070223901880177807394069118652332268079408715453605627979144141973584035453955429082169618 (-12158006698240586416149/3143555000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1358980334395767758516840347077202632706717419256818776282193359481200418128577202319404700851624609818618181756895386817935079864753887324848902973738013953619352825475768347829425873534096569257232977475959450872181009172004677624396933446144129 (-37064928008898293306001081/9823609375000000000000000:ℚ) true)))

private theorem packedTree93OK : packedTree93.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 765 29 4 :=
  .split 1 true packedTree92 packedTree93

private theorem packedTree94OK : packedTree94.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree93OK⟩

private def packedTree95 : ClippedChartTree 765 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1946036023730765833846272589692032029729712930041511204204283764048619560072935612891638273062968614088277877389524705362134949466803967010512697430019244803781358288517647653661274635868458710709959359913412500360898688000426503152342879849148545 (-986051214225622657341723/253512500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1385652261892630279471883308502390718029534358192424252649454996888514072198026489555713375160835119199892541006740166669539751416425396312135319279879552773300803056804183904090266535727805787008472252653424789062539453828393602778929114754302225 (-8989574176244024678896947/2311437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1115068820466288525427072459588925568754562020529701401886562039723120298076658513579040928167888144746749164597576099048803374196793078472554587428813711305552285383056724483230966956570601801584408670789325626550150619867619328898301424464974098 (-152236177419645704266451229/39294437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1360584747227886141752435133960790415790692307956952602135304697771382856472086868670596583284185045513247639235014488742240298451818239925193366596131842317089225801334970543887650718461392654518801162599277235383773247085456031138663428811878529 (-148262468893853001900097833/39294437500000000000000000:ℚ) true)))

private theorem packedTree95OK : packedTree95.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree96 : ClippedChartTree 765 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2573452188597661941006145900946458259524959226649651729268992165250496026305282144405220630684498903459728295947555124444110734332780263787755670757162666948935749050655714035532045194765527358010751823702932946758245495161376836478155603052896538 (-122351946644325358297625457/31435550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1986245687529982898025195838076326329604226478629628089925410033381288240984802901596513129208755765427116310824869862232541884747456035143962535015627811384241002151574774019000791015235156137122122226065434582497312143804470244436703950445297793 (-606455738738915731198461141/157177750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2033990650436187414564797214482772984641060738010802146049850346876807572462962291412490024749318568367530686283843802776827979468603195238862430532910681490979574343874948164107973585955044556986993368024365171706463951447591941416789967580688513 (-18722989875398203084603227/4911804687500000000000000:ℚ) true))

private theorem packedTree96OK : packedTree96.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree97 : ClippedChartTree 765 29 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2214537247415784282473368998673136346527783003551598308715519752499792299776407404937363288645785231334788590267865426863403951638763952294179212149352751551013525092563046959677344499315092876017823972461919310594863063723488052136748328772657425 (-1218610995877763197392854511/314355500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1610827983659217621193073465306959041572164011868256832847654240969701239797502493525666325988128634607884559204289293304185659204727915257102553824503074491081422903189221834692312777480843650595419425551031413577807946668798546826524919245660434 (-1215413367864227703803666361/314355500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 836266816829040070804395076761567382465393365331383470545620323070118454907101288095688051565028860275443382747223241655207247824096719419082410295180261406402196822405184148001564345835852261375334861755786750373805369649696253467731861561262347 (-610530127460258129394069321/157177750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 345935755994582932731802612025055505250451144172638952086467365335781801550670394208423453843755485090884016047811004199924843410819327841268236755230211711702090315148043622477050176852295929549312873521078792883789594331525877247935733615071361 (-120371282066534344908024639/31435550000000000000000000:ℚ) true))

private theorem packedTree97OK : packedTree97.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree98 : ClippedChartTree 765 29 4 :=
  .split 0 false packedTree96 packedTree97

private theorem packedTree98OK : packedTree98.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree96OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 765 29 4 :=
  .split 1 true packedTree95 packedTree98

private theorem packedTree99OK : packedTree99.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree95OK,packedTree98OK⟩

private def packedTree100 : ClippedChartTree 765 29 4 :=
  .split 1 false packedTree94 packedTree99

private theorem packedTree100OK : packedTree100.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree94OK,packedTree99OK⟩

private def packedTree101 : ClippedChartTree 765 29 4 :=
  .split 2 true packedTree89 packedTree100

private theorem packedTree101OK : packedTree101.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree89OK,packedTree100OK⟩

private def packedTree102 : ClippedChartTree 765 29 4 :=
  .split 0 true packedTree64 packedTree101

private theorem packedTree102OK : packedTree102.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree101OK⟩

private def packedTree103 : ClippedChartTree 765 29 4 :=
  .split 2 false packedTree41 packedTree102

private theorem packedTree103OK : packedTree103.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree102OK⟩

private def packedTree104 : ClippedChartTree 765 29 4 :=
  .split 0 false packedTree28 packedTree103

private theorem packedTree104OK : packedTree104.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree103OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree104 from rfl]
  exact packedTree104OK

private theorem numeric310Signed330TailsG0S12Grouped4Support16 (p : ℝ) (hL : (20281/6400 : ℝ)≤p) (hU : p≤(25401/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(20281/6400 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (20281/6400:ℚ) (25401/8000:ℚ) (25401/17401:ℚ) supportGrid310SharedP25401D8000N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25401D8000N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S12Grouped4Support16 (p K : ℝ) (hL : (20281/6400 : ℝ)≤p) (hU : p≤(25401/8000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((737480780559/314355500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((72354410759/62871100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(97226566763/78125000000 : ℝ) := by
    change (1:ℝ)+(((19101566763/78125000000:ℚ):ℚ):ℝ)=(97226566763/78125000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14143711396181/10000000000000 : ℝ) := by
    change (1:ℝ)+(((19101566763/78125000000:ℚ):ℚ):ℝ)+(((1698710850517/10000000000000:ℚ):ℚ):ℝ)=(14143711396181/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (20281/6400 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(97226566763/78125000000:ℚ)) (y:=(2:ℚ)) (p:=(20281/6400:ℚ)) ⟨97226566763, 78125000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14143711396181/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(20281/6400:ℚ)) ⟨14143711396181, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S12Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (20281/6400 : ℝ)≤p) (hU : p≤(25401/8000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((72354410759/62871100000:ℚ):ℝ) ((737480780559/314355500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S12Grouped4Support16

#print axioms solution
